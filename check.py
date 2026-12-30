#!/usr/bin/env python3
"""\
One-file proof checker.

Run from this directory:

    python3 check.py FILE
    python3 check.py --quiet FILE

The four stages are separate sections of this file:

  parse     source text becomes declarations
  names     binders are checked and data types are registered
  compute   zeta, beta, eta, unfold, and case rewrite a term
  prove     a proof is rewritten into the proposition it proves

Trees, substitution, printing, and the log sit above those stages.
A step is named after the function that performed it.
« » marks the subterm a computation replaced.

A definition or data declaration that is rejected stops the file.
A theorem that is rejected is reported, and later declarations are still
checked. The rejected theorem is not registered.
"""

import re
import sys
from contextlib import contextmanager
from dataclasses import dataclass, field, replace

# ------------------------------------------------------------------------
# Trees. Later stages only read these nodes and build new ones.
# ------------------------------------------------------------------------

class ProofError(Exception):
    def __init__(self, message, pos=(1, 1)):
        super().__init__(message)
        self.pos = pos


@dataclass(frozen=True)
class Expr:
    pos: tuple = field(default=(1, 1), compare=False, kw_only=True)


@dataclass(frozen=True)
class Var(Expr):
    """A name. It may be local, or declared earlier in the file."""
    name: str


@dataclass(frozen=True)
class Sort(Expr):
    """PROP, TYPE, or the internal TYPE 1 (the type of TYPE)."""
    name: str


@dataclass(frozen=True)
class App(Expr):
    """fun applied to one argument. f(a, b) is App(App(f, a), b)."""
    fun: Expr
    arg: Expr


@dataclass(frozen=True)
class Fun(Expr):
    """FUN (param : domain) => body. A function, not a function type."""
    param: str
    domain: Expr
    body: Expr


@dataclass(frozen=True)
class Arrow(Expr):
    """A function type. param is '_' when the arrow was written A -> B
    and the name is not stored. (x : A) -> B stores x."""
    param: str
    domain: Expr
    body: Expr


@dataclass(frozen=True)
class Eq(Expr):
    """The proposition lhs = rhs. Both sides must be data."""
    lhs: Expr
    rhs: Expr


@dataclass(frozen=True)
class Let(Expr):
    """LET name : domain BE value IN body."""
    name: str
    domain: Expr
    value: Expr
    body: Expr


@dataclass(frozen=True)
class Refl(Expr):
    """REFL, or REFL(term). With no term, the goal supplies it."""
    term: Expr | None = None


@dataclass(frozen=True)
class Sym(Expr):
    """SYM(proof). Turns a = b into b = a."""
    proof: Expr


@dataclass(frozen=True)
class Trans(Expr):
    """TRANS(left, right). Chains a = b and b = c into a = c."""
    left: Expr
    right: Expr


@dataclass(frozen=True)
class Cong(Expr):
    """CONG(fn, eq). From a = b, concludes fn(a) = fn(b)."""
    fn: Expr
    eq: Expr


@dataclass(frozen=True)
class Case(Expr):
    """One branch of a match: constructor, field names, WITH names, body."""
    ctor: str
    params: tuple
    rec_names: tuple
    body: Expr


@dataclass(frozen=True)
class Match(Expr):
    """MATCH scrutinee CASE ... END.

    The scrutinee is a name, not an expression. The grammar only allows
    a name there, and later rules look that name up in the local scope.
    """
    scrutinee: str
    cases: tuple

# The three sorts. TYPE 1 is never written in a file. It is the type of TYPE.
PROP = Sort("PROP")
TYPE = Sort("TYPE")
BIG = Sort("TYPE 1")

def children(expr):
    """Direct subexpressions, in the order a rewrite walks them.

    Names, sorts, and the match scrutinee are not expressions, so they
    are not children. A match's branches are not children either: a
    computation step does not rewrite inside a MATCH. The branch is
    used only when a defined function's matched argument is a constructor.
    """
    if isinstance(expr, App):
        return [expr.fun, expr.arg]
    if isinstance(expr, (Fun, Arrow)):
        return [expr.domain, expr.body]
    if isinstance(expr, Eq):
        return [expr.lhs, expr.rhs]
    if isinstance(expr, Let):
        return [expr.domain, expr.value, expr.body]
    if isinstance(expr, Refl):
        return [expr.term] if isinstance(expr.term, Expr) else []
    if isinstance(expr, Sym):
        return [expr.proof]
    if isinstance(expr, Trans):
        return [expr.left, expr.right]
    if isinstance(expr, Cong):
        return [expr.fn, expr.eq]
    if isinstance(expr, Case):
        return [expr.body]
    return []

def put_child(expr, path, new):
    """A copy of expr with the subtree at path replaced by new.

    path is a tuple of child indexes, left to right. The empty path
    means the whole expression.
    """
    if not path:
        return new
    index, rest = path[0], path[1:]
    kids = children(expr)
    kids[index] = put_child(kids[index], rest, new)
    return _with_children(expr, kids)

def _with_children(expr, kids):
    if isinstance(expr, App):
        return replace(expr, fun=kids[0], arg=kids[1])
    if isinstance(expr, (Fun, Arrow)):
        return replace(expr, domain=kids[0], body=kids[1])
    if isinstance(expr, Eq):
        return replace(expr, lhs=kids[0], rhs=kids[1])
    if isinstance(expr, Let):
        return replace(expr, domain=kids[0], value=kids[1], body=kids[2])
    if isinstance(expr, Refl):
        return replace(expr, term=kids[0])
    if isinstance(expr, Sym):
        return replace(expr, proof=kids[0])
    if isinstance(expr, Trans):
        return replace(expr, left=kids[0], right=kids[1])
    if isinstance(expr, Cong):
        return replace(expr, fn=kids[0], eq=kids[1])
    if isinstance(expr, Case):
        return replace(expr, body=kids[0])
    raise ProofError(f"cannot rebuild {type(expr).__name__}", expr.pos)

def strip_apps(expr):
    """Head and argument list of a chain of applications."""
    args = []
    while isinstance(expr, App):
        args.append(expr.arg)
        expr = expr.fun
    args.reverse()
    return expr, args

def head_name(expr):
    """Outermost name in an application chain, or None."""
    head, _args = strip_apps(expr)
    if isinstance(head, Var):
        return head.name
    return None

def apply_args(head, args, pos=(1, 1)):
    """Build head(args[0], args[1], ...) as nested applications."""
    expr = head
    for arg in args:
        expr = App(expr, arg, pos=pos)
    return expr

# ------------------------------------------------------------------------
# Substitution and alpha-equivalence, shared by names, compute, and prove.
# ------------------------------------------------------------------------


def free_vars(expr):
    """Names used in expr that are not bound inside expr.

    A MATCH scrutinee is stored as a bare name, not as a Var node, and
    this function does not add it. A use of that same name inside a
    branch body is still free. The dependency check on a definition
    compares the scrutinee string itself with this set; it does not ask
    the match node.
    """
    if isinstance(expr, Var):
        return {expr.name}
    if isinstance(expr, (Fun, Arrow)):
        return free_vars(expr.domain) | (free_vars(expr.body) - {expr.param})
    if isinstance(expr, Let):
        outside = free_vars(expr.domain) | free_vars(expr.value)
        return outside | (free_vars(expr.body) - {expr.name})
    if isinstance(expr, Match):
        found = set()
        for case in expr.cases:
            bound = set(case.params) | set(case.rec_names)
            found |= free_vars(case.body) - bound
        return found
    if isinstance(expr, Case):
        bound = set(expr.params) | set(expr.rec_names)
        return free_vars(expr.body) - bound
    if isinstance(expr, Expr):
        found = set()
        for child in children(expr):
            found |= free_vars(child)
        return found
    return set()


def fresh(base, avoid):
    if base not in avoid:
        return base
    n = 1
    while f"{base}_{n}" in avoid:
        n += 1
    return f"{base}_{n}"


def _under_binders(names, body, mapping, pos):
    """Substitute in body, skipping names this binder hides.

    Returns the (possibly renamed) binder names and the new body.
    """
    hidden = set(names)
    active = {
        name: value
        for name, value in mapping.items()
        if name not in hidden and name in free_vars(body)
    }
    if not active:
        return tuple(names), body

    avoid = set(free_vars(body)) | set(mapping) | hidden
    for value in active.values():
        avoid |= free_vars(value)

    renamed = {}
    new_names = []
    for name in names:
        if any(name in free_vars(value) for value in active.values()):
            new = fresh(name, avoid)
            avoid.add(new)
            renamed[name] = Var(new, pos=pos)
            new_names.append(new)
        else:
            new_names.append(name)
    if renamed:
        body = subst(body, renamed)
    return tuple(new_names), subst(body, active)


def subst(expr, mapping):
    """Replace free names. mapping is a dict from name to expression."""
    if not mapping or expr is None:
        return expr
    if isinstance(expr, Var):
        return mapping.get(expr.name, expr)
    if isinstance(expr, (Fun, Arrow)):
        domain = subst(expr.domain, mapping)
        (param,), body = _under_binders(
            (expr.param,), expr.body, mapping, expr.pos
        )
        return replace(expr, param=param, domain=domain, body=body)
    if isinstance(expr, Let):
        domain = subst(expr.domain, mapping)
        value = subst(expr.value, mapping)
        (name,), body = _under_binders(
            (expr.name,), expr.body, mapping, expr.pos
        )
        return replace(expr, name=name, domain=domain, value=value, body=body)
    if isinstance(expr, Match):
        cases = tuple(subst(case, mapping) for case in expr.cases)
        return replace(expr, cases=cases)
    if isinstance(expr, Case):
        binders = (*expr.params, *expr.rec_names)
        new_binders, body = _under_binders(binders, expr.body, mapping, expr.pos)
        cut = len(expr.params)
        return replace(
            expr,
            params=new_binders[:cut],
            rec_names=new_binders[cut:],
            body=body,
        )
    if isinstance(expr, Expr):
        return _map_children(expr, lambda child: subst(child, mapping))
    return expr


def _map_children(expr, fn):
    acc = expr
    for index, child in enumerate(children(expr)):
        acc = put_child(acc, (index,), fn(child))
    return acc


def alpha_eq(a, b, env=None, bound_b=None):
    """True when a and b are the same up to binder names.

    env maps a binder name on the left to the binder name on the right.
    A free name on the left matches only the same free name on the right.
    """
    if env is None:
        env = {}
    if bound_b is None:
        bound_b = set()
    if isinstance(a, Var) and isinstance(b, Var):
        if a.name in env:
            return env[a.name] == b.name
        return b.name not in bound_b and a.name == b.name
    if type(a) is not type(b):
        return False
    if isinstance(a, Sort):
        return a.name == b.name
    if isinstance(a, Match):
        if a.scrutinee != b.scrutinee or len(a.cases) != len(b.cases):
            return False
        return all(
            alpha_eq(left, right, env, bound_b)
            for left, right in zip(a.cases, b.cases)
        )
    if isinstance(a, Case):
        if (
            a.ctor != b.ctor
            or len(a.params) != len(b.params)
            or len(a.rec_names) != len(b.rec_names)
        ):
            return False
        next_env = dict(env)
        next_bound = set(bound_b)
        for left, right in zip(a.params, b.params):
            next_env[left] = right
            next_bound.add(right)
        for left, right in zip(a.rec_names, b.rec_names):
            next_env[left] = right
            next_bound.add(right)
        return alpha_eq(a.body, b.body, next_env, next_bound)
    if isinstance(a, (Fun, Arrow)):
        if not alpha_eq(a.domain, b.domain, env, bound_b):
            return False
        next_env = dict(env)
        next_env[a.param] = b.param
        return alpha_eq(a.body, b.body, next_env, set(bound_b) | {b.param})
    if isinstance(a, Let):
        if not (
            alpha_eq(a.domain, b.domain, env, bound_b)
            and alpha_eq(a.value, b.value, env, bound_b)
        ):
            return False
        next_env = dict(env)
        next_env[a.name] = b.name
        return alpha_eq(a.body, b.body, next_env, set(bound_b) | {b.name})
    if isinstance(a, Expr):
        left, right = children(a), children(b)
        return len(left) == len(right) and all(
            alpha_eq(x, y, env, bound_b) for x, y in zip(left, right)
        )
    return a == b


def same(a, b):
    """The comparison the checker uses for types and for the two sides
    of a rewritten equation."""
    return alpha_eq(a, b)


# ------------------------------------------------------------------------
# Show. Printing a tree back as source, with an optional marked redex.
# ------------------------------------------------------------------------

def show(expr, mark=None):
    """Return (source text, (start, end) of the marked path).

    start == end means nothing was marked. Child indexes follow children().
    """
    out = []
    span = [0, 0]
    seen = [False]

    def put(piece):
        out.append(piece)

    def go(node, path, wrap=()):
        start = len("".join(out))
        parens = isinstance(node, wrap)
        if parens:
            put("(")

        def here(index, inner=()):
            go(children(node)[index], path + (index,), inner)

        if isinstance(node, (Var, Sort)):
            put(node.name)
        elif isinstance(node, App):
            args = []
            head, head_path = node, path
            while isinstance(head, App):
                args.insert(0, (head.arg, head_path + (1,)))
                head, head_path = head.fun, head_path + (0,)
            go(head, head_path, (Fun, Arrow, Eq))
            put("(")
            for i, (arg, arg_path) in enumerate(args):
                if i:
                    put(", ")
                go(arg, arg_path)
            put(")")
        elif isinstance(node, Fun):
            put(f"FUN ({node.param} : ")
            here(0)
            put(") => ")
            here(1)
        elif isinstance(node, Arrow):
            if node.param in free_vars(node.body):
                put(f"({node.param} : ")
                here(0)
                put(")")
            else:
                here(0, (Arrow, Fun))
            put(" -> ")
            here(1)
        elif isinstance(node, Let):
            put(f"LET {node.name} : ")
            here(0)
            put(" BE ")
            here(1)
            put(" IN ")
            here(2)
        elif isinstance(node, Eq):
            here(0, (Arrow, Fun, Eq))
            put(" = ")
            here(1, (Arrow, Fun, Eq))
        elif isinstance(node, Match):
            put("MATCH " + node.scrutinee)
            for case in node.cases:
                put(" CASE " + case.ctor)
                if case.params:
                    put("(" + ", ".join(case.params) + ")")
                if case.rec_names:
                    put(" WITH " + ", ".join(case.rec_names))
                put(": " + text(case.body))
            put(" END")
        elif isinstance(node, Refl):
            put("REFL")
            if node.term is not None:
                put("(")
                here(0)
                put(")")
        elif isinstance(node, (Sym, Trans, Cong)):
            put(type(node).__name__.upper())
            put("(")
            kids = children(node)
            for i in range(len(kids)):
                if i:
                    put(", ")
                here(i)
            put(")")
        else:
            put(type(node).__name__.upper())
        if parens:
            put(")")
        if path == mark:
            span[:] = [start, len("".join(out))]
            seen[0] = True

    go(expr, ())
    return "".join(out), (span if seen[0] else None)


def text(expr):
    if not isinstance(expr, Expr):
        return str(expr)
    return show(expr)[0]


def marked(expr, path):
    """text(expr) with « » around the subtree at path."""
    rendered, span = show(expr, mark=path)
    if not span:
        return rendered
    start, end = span
    return rendered[:start] + "«" + rendered[start:end] + "»" + rendered[end:]


def outline(expr, indent=0):
    """Indented tree. This is the parse stage's readable form."""
    pad = "  " * indent
    if isinstance(expr, Var):
        return f"{pad}name {expr.name}"
    if isinstance(expr, Sort):
        return f"{pad}sort {expr.name}"
    if isinstance(expr, App):
        head, args = strip_apps(expr)
        lines = [f"{pad}apply"]
        lines.append(outline(head, indent + 1))
        for arg in args:
            lines.append(outline(arg, indent + 1))
        return "\n".join(lines)
    if isinstance(expr, Fun):
        lines = [f"{pad}function {expr.param}"]
        lines.append(outline(expr.domain, indent + 1))
        lines.append(outline(expr.body, indent + 1))
        return "\n".join(lines)
    if isinstance(expr, Arrow):
        label = "arrow" if expr.param == "_" else f"arrow {expr.param}"
        lines = [f"{pad}{label}"]
        lines.append(outline(expr.domain, indent + 1))
        lines.append(outline(expr.body, indent + 1))
        return "\n".join(lines)
    if isinstance(expr, Eq):
        lines = [f"{pad}equation"]
        lines.append(outline(expr.lhs, indent + 1))
        lines.append(outline(expr.rhs, indent + 1))
        return "\n".join(lines)
    if isinstance(expr, Let):
        lines = [f"{pad}let {expr.name}"]
        lines.append(outline(expr.domain, indent + 1))
        lines.append(outline(expr.value, indent + 1))
        lines.append(outline(expr.body, indent + 1))
        return "\n".join(lines)
    if isinstance(expr, Refl):
        if expr.term is None:
            return f"{pad}refl"
        return f"{pad}refl\n" + outline(expr.term, indent + 1)
    if isinstance(expr, Sym):
        return f"{pad}sym\n" + outline(expr.proof, indent + 1)
    if isinstance(expr, Trans):
        return (
            f"{pad}trans\n"
            + outline(expr.left, indent + 1)
            + "\n"
            + outline(expr.right, indent + 1)
        )
    if isinstance(expr, Cong):
        return (
            f"{pad}cong\n"
            + outline(expr.fn, indent + 1)
            + "\n"
            + outline(expr.eq, indent + 1)
        )
    if isinstance(expr, Match):
        lines = [f"{pad}match {expr.scrutinee}"]
        for case in expr.cases:
            fields = ", ".join(case.params)
            rec = ", ".join(case.rec_names)
            extra = f"({fields})" if fields else ""
            if rec:
                extra += f" with {rec}"
            lines.append(f"{pad}  case {case.ctor}{extra}")
            lines.append(outline(case.body, indent + 2))
        return "\n".join(lines)
    if isinstance(expr, Case):
        return outline(expr.body, indent)
    return f"{pad}{text(expr)}"


# ------------------------------------------------------------------------
# The step log. Stages record into it. The runner prints it at the end.
# ------------------------------------------------------------------------

class Log:
    def __init__(self):
        self.events = []
        self.depth = 0
        self.count = 0
        self.stage_name = None

    def stage(self, name):
        """Label a run of one stage. A repeated name prints nothing."""
        if name == self.stage_name:
            return
        self.stage_name = name
        if self.depth:
            self.say("")
        self.say(f"--- stage {name}")

    def say(self, text):
        self.events.append(("say", self.depth, text))

    def table(self, title, rows):
        """rows is a list of tuples. The first row is the header."""
        self.events.append(("table", self.depth, title, list(rows)))

    def step(self, rule, before, after, note="", used=(), where="", kind="rewrite"):
        self.count += 1
        self.events.append((
            "step", self.depth, self.count, rule, before, after, note,
            tuple(used), where, kind,
        ))

    def reset_steps(self):
        self.count = 0

    def push(self):
        self.depth += 1

    def pop(self):
        self.depth = max(0, self.depth - 1)


def _fit(rows):
    widths = [0] * max(len(row) for row in rows)
    for row in rows:
        for i, cell in enumerate(row):
            widths[i] = max(widths[i], len(str(cell)))
    lines = []
    for index, row in enumerate(rows):
        cells = [str(cell).ljust(widths[i]) for i, cell in enumerate(row)]
        lines.append("  ".join(cells).rstrip())
        if index == 0:
            lines.append("  ".join("-" * w for w in widths))
    return lines


def render(log):
    lines = []
    for event in log.events:
        kind = event[0]
        pad = "  " * event[1]
        if kind == "say":
            text = event[2]
            if text == "":
                lines.append("")
            else:
                for piece in text.split("\n"):
                    lines.append(pad + piece)
        elif kind == "table":
            _kind, _depth, title, rows = event
            if title:
                lines.append(pad + title)
            if rows:
                for line in _fit(rows):
                    lines.append(pad + "  " + line)
        elif kind == "step":
            (_k, _d, n, rule, before, after, note, used, where, how) = event
            lines.append("")
            head = f"step {n}  {rule}"
            if where:
                head += f"   ({where})"
            lines.append(pad + head)
            for item in used:
                lines.append(pad + "  uses    " + item)
            if how == "proves":
                lines.append(pad + "  term    " + before)
                lines.append(pad + "  gives   " + after)
            else:
                lines.append(pad + "  before  " + before)
                lines.append(pad + "  after   " + after)
            if note:
                lines.append(pad + "  note    " + note)
    return "\n".join(lines).rstrip() + "\n"


# ------------------------------------------------------------------------
# Stage parse. Source text becomes declarations.
# ------------------------------------------------------------------------

KEYWORDS = {
    "DATA", "TYPE", "PROP", "DEF", "THEOREM", "PROOF", "FUN", "LET",
    "MATCH", "CASE", "WITH", "END", "REFL", "SYM", "TRANS", "CONG",
    "AS", "BE", "IN",
}
KEYWORD_RE = re.compile(r"[A-Z]{2,}\Z")
CAPITAL = re.compile(r"[A-Z][a-z0-9_]*\Z")
LOWER = re.compile(r"[a-z][a-z0-9_]*\Z")
TOKEN = re.compile(r"\s+|#[^\n]*|->|=>|\w+|.")


@dataclass(frozen=True)
class TypeDecl:
    """DATA Name = ctor | ctor(Field, Field) END. Field is a data-type name."""
    name: str
    ctors: tuple
    pos: tuple


@dataclass(frozen=True)
class ValueDecl:
    """DEF or THEOREM. params are (name, type expression, position)."""
    kind: str
    name: str
    params: tuple
    declared: object
    body: object
    pos: tuple


class Parser:
    def __init__(self, source):
        self.tokens = []
        self.i = 0
        line, col = 1, 1
        for piece in TOKEN.findall(source):
            if not piece.isspace() and not piece.startswith("#"):
                self.tokens.append((piece, (line, col)))
            if "\n" in piece:
                line += piece.count("\n")
                col = len(piece) - piece.rfind("\n")
            else:
                col += len(piece)
        self.tokens.append(("<end of file>", (line, col)))

    def _at(self, ahead=0):
        return self.tokens[min(self.i + ahead, len(self.tokens) - 1)]

    def peek(self, ahead=0):
        return self._at(ahead)[0]

    def next(self):
        tok = self._at(0)
        self.i += 1
        return tok

    def accept(self, word):
        if self.peek() == word:
            return self.next()
        return None

    def expect(self, word):
        found, pos = self.next()
        if found != word:
            raise ProofError(f"expected '{word}', found '{found}'", pos)

    def name(self):
        word, pos = self.next()
        if (
            word in KEYWORDS
            or KEYWORD_RE.match(word)
            or not (CAPITAL.match(word) or LOWER.match(word))
        ):
            raise ProofError(f"'{word}' is not a valid name", pos)
        return word, pos

    def many(self, read_one):
        """A parenthesized, comma-separated list of at least one item."""
        self.expect("(")
        found = [read_one()]
        while self.accept(","):
            found.append(read_one())
        self.expect(")")
        return found

    def typed_name(self):
        name, pos = self.name()
        self.expect(":")
        return name, self.plain(), pos

    def expression(self):
        """A proof or a definition body: MATCH, FUN, LET, or a plain term."""
        pos = self._at()[1]
        if self.accept("MATCH"):
            return self.match(pos)
        if self.accept("FUN"):
            return self.function(pos, self.expression)
        if self.accept("LET"):
            name, domain, _pos = self.typed_name()
            self.expect("BE")
            value = self.expression()
            self.expect("IN")
            return Let(name, domain, value, self.expression(), pos=pos)
        return self.plain()

    def function(self, pos, read_body):
        self.expect("(")
        name, domain, _pos = self.typed_name()
        self.expect(")")
        self.expect("=>")
        return Fun(name, domain, read_body(), pos=pos)

    def plain(self):
        """An expression that is not itself a MATCH or a LET.

        Arrows group to the right. '=' binds tighter than '->', and
        a = b = c is not allowed because the right side of '=' is an
        application, not another equation.
        """
        pos = self._at()[1]
        if self.accept("FUN"):
            return self.function(pos, self.plain)
        if self.peek() == "MATCH":
            raise ProofError(
                "MATCH may only follow PROOF, AS, BE, or a CASE colon", pos
            )
        if self.peek() == "(" and self.peek(2) == ":":
            self.next()
            name, domain, _pos = self.typed_name()
            self.expect(")")
            self.expect("->")
            return Arrow(name, domain, self.plain(), pos=pos)
        left = self.application()
        if self.accept("="):
            left = Eq(left, self.application(), pos=pos)
        if self.accept("->"):
            return Arrow("_", left, self.plain(), pos=pos)
        return left

    def application(self):
        """An atom and at most one argument list. f(a, b) is nested App."""
        expr = self.atom()
        if self.peek() != "(":
            return expr
        for arg in self.many(self.plain):
            expr = App(expr, arg, pos=expr.pos)
        if self.peek() == "(":
            raise ProofError(
                "write arguments in one list, as in f(a, b)",
                self._at()[1],
            )
        return expr

    def atom(self):
        word, pos = self._at()
        if self.accept("("):
            expr = self.plain()
            self.expect(")")
            return expr
        if word == "PROP":
            self.next()
            return Sort("PROP", pos=pos)
        if word == "TYPE":
            self.next()
            return Sort("TYPE", pos=pos)
        if word == "REFL":
            self.next()
            args = self.many(self.plain) if self.peek() == "(" else []
            if len(args) > 1:
                raise ProofError("REFL takes at most one argument", pos)
            return Refl(*args, pos=pos)
        if word in ("SYM", "TRANS", "CONG"):
            self.next()
            kind, count = {
                "SYM": (Sym, 1), "TRANS": (Trans, 2), "CONG": (Cong, 2),
            }[word]
            args = self.many(self.plain)
            if len(args) != count:
                raise ProofError(f"{word} takes {count} argument(s)", pos)
            return kind(*args, pos=pos)
        return Var(self.name()[0], pos=pos)

    def match(self, pos):
        scrutinee, _pos = self.name()
        cases = []
        while self.accept("CASE"):
            ctor, at = self.name()
            fields = []
            dup = None
            if self.peek() == "(":
                self.expect("(")
                while True:
                    field_name, npos = self.name()
                    if field_name in fields and dup is None:
                        dup = (field_name, npos)
                    fields.append(field_name)
                    if not self.accept(","):
                        break
                self.expect(")")
            rec_names = []
            if self.accept("WITH"):
                while True:
                    rec, npos = self.name()
                    if (rec in fields or rec in rec_names) and dup is None:
                        dup = (rec, npos)
                    rec_names.append(rec)
                    if not self.accept(","):
                        break
            if dup is not None:
                bad, npos = dup
                raise ProofError(f"dup binder {bad}", npos)
            self.expect(":")
            body = self.expression()
            cases.append(Case(ctor, tuple(fields), tuple(rec_names), body, pos=at))
        self.expect("END")
        return Match(scrutinee, tuple(cases), pos=pos)

    def declarations(self):
        found = []
        while self.peek() != "<end of file>":
            word, at = self.next()
            if word == "DATA":
                name, pos = self.name()
                self.expect("=")
                ctors = []
                while True:
                    ctor, cpos = self.name()
                    if self.peek() == "(":
                        fields = self.many(lambda: self.name()[0])
                    else:
                        fields = []
                    ctors.append((ctor, tuple(fields), cpos))
                    if not self.accept("|"):
                        break
                self.expect("END")
                found.append(TypeDecl(name, tuple(ctors), pos))
            elif word in ("DEF", "THEOREM"):
                name, pos = self.name()
                if self.peek() == "(":
                    params = tuple(self.many(self.typed_name))
                else:
                    params = ()
                self.expect(":")
                declared = self.plain()
                self.expect("AS" if word == "DEF" else "PROOF")
                body = self.expression()
                self.expect("END")
                found.append(ValueDecl(word, name, params, declared, body, pos))
            else:
                raise ProofError("expected DATA, DEF or THEOREM", at)
        return found


def parse(source):
    """The parse stage. Returns a list of TypeDecl and ValueDecl."""
    return Parser(source).declarations()


# ------------------------------------------------------------------------
# Stage compute. Five rewrite rules, innermost first.
# ------------------------------------------------------------------------

LIMIT = 10000


def recursive_fields(case, data):
    """Field names whose type is the data type being matched.

    data maps a type name to a dict of constructor name -> field types.
    The field names come from the case, in the constructor's order.
    """
    for owner, ctors in data.items():
        if case.ctor not in ctors:
            continue
        found = []
        for field_name, field_ty in zip(case.params, ctors[case.ctor]):
            result = field_ty
            while isinstance(result, Arrow):
                result = result.body
            if head_name(result) == owner:
                found.append(field_name)
        return found
    return []


def compute_zeta(expr, _defs, _data):
    """LET x : A BE v IN body  →  body with x replaced by v."""
    if not isinstance(expr, Let):
        return None
    new = subst(expr.body, {expr.name: expr.value})
    note = f"{expr.name} is replaced by its value"
    return new, note, ()


def compute_beta(expr, _defs, _data):
    """(FUN (x : A) => body)(argument)  →  body with x replaced by the argument."""
    if not (isinstance(expr, App) and isinstance(expr.fun, Fun)):
        return None
    fn = expr.fun
    new = subst(fn.body, {fn.param: expr.arg})
    note = f"{fn.param} is replaced by the argument"
    return new, note, ()


def compute_eta(expr, _defs, _data):
    """FUN (x : A) => f(x)  →  f, when x does not occur in f."""
    if not (
        isinstance(expr, Fun)
        and isinstance(expr.body, App)
        and isinstance(expr.body.arg, Var)
        and expr.body.arg.name == expr.param
        and expr.param not in free_vars(expr.body.fun)
    ):
        return None
    note = (
        f"{expr.param} is applied once and does not occur in the function, "
        "so the wrapper drops away"
    )
    return expr.body.fun, note, ()


def compute_def(expr, defs, data):
    """Unfold a definition, or take the matching branch.

    Returns None when this is not a fully applied definition, or when
    the matched argument is not a constructor yet. The first item of
    the returned tuple is the rule name: compute_unfold or compute_case.
    """
    head, args = strip_apps(expr)
    if not isinstance(head, Var) or head.name not in defs:
        return None
    params, body = defs[head.name]
    if len(args) != len(params):
        return None
    env = dict(zip(params, args))
    called = head.name if not params else f"{head.name}({', '.join(params)})"
    if not isinstance(body, Match):
        new = subst(body, env)
        used = (f"{called} AS {text(body)}",)
        note = f"{head.name} is fully applied, so the call becomes its body"
        return "compute_unfold", new, note, used

    scrutinee = body.scrutinee
    scr_val = env.get(scrutinee)
    if scr_val is None:
        return None
    ctor, parts = strip_apps(scr_val)
    if not isinstance(ctor, Var):
        return None
    for case in body.cases:
        if ctor.name != case.ctor:
            continue
        env.update(zip(case.params, parts))
        smaller = recursive_fields(case, data)
        rec_used = []
        for rec_name, part in zip(case.rec_names, smaller):
            call = head
            for param, arg in zip(params, args):
                piece = env[part] if param == scrutinee else arg
                call = App(call, piece, pos=expr.pos)
            env[rec_name] = call
            rec_used.append(f"{rec_name} stands for {text(call)}")
        new = subst(case.body, env)
        used = (
            f"{called} matches {scrutinee}",
            f"{scrutinee} is {text(scr_val)}",
            f"branch {case.ctor} body is {text(case.body)}",
            *rec_used,
        )
        note = (
            f"{head.name} matches on {scrutinee}, which starts with {ctor.name}, "
            "so that branch replaces the call"
        )
        return "compute_case", new, note, used
    return None


def _at_node(expr, defs, data):
    for rule in (compute_zeta, compute_beta, compute_eta):
        hit = rule(expr, defs, data)
        if hit is not None:
            new, note, used = hit
            return rule.__name__, new, note, used
    return compute_def(expr, defs, data)


def one_redex(expr, defs, data, path=()):
    """The leftmost innermost redex, or None.

    Returns (path, rule, replacement, note, used).
    """
    for index, child in enumerate(children(expr)):
        found = one_redex(child, defs, data, path + (index,))
        if found is not None:
            return found
    hit = _at_node(expr, defs, data)
    if hit is None:
        return None
    rule, new, note, used = hit
    return path, rule, new, note, used


def normalize(expr, env, explain=False, where=""):
    """Rewrite expr until no rule applies. Returns the final expression.

    When explain is true, each replacement is recorded on env.log.
    """
    current = expr
    for _ in range(LIMIT):
        found = one_redex(current, env.defs, env.data)
        if found is None:
            return current
        path, rule, new, note, used = found
        before = marked(current, path)
        current = put_child(current, path, new)
        if explain:
            env.log.stage("compute")
            env.log.step(
                rule, before, marked(current, path), note, used, where=where
            )
    raise ProofError("computation is taking too long", getattr(current, "pos", (1, 1)))


# ------------------------------------------------------------------------
# Stage names. Binders, data types, and the global tables.
# ------------------------------------------------------------------------

def strictly_positive(name, ty):
    """name occurs in ty only as a result, never as an input.

    Constructor fields in this language are data-type names, so the
    occurrence is never under an arrow. The check is the rule anyway.
    """
    if isinstance(ty, Arrow):
        if name in free_vars(ty.domain):
            return False
        return strictly_positive(name, ty.body)
    return True


def has_match(expr):
    """True when expr, after unwrapping functions, is a match.

    A let is not unwrapped. A match buried in a let is therefore not
    reported here; the definition is checked as an ordinary let.
    """
    while isinstance(expr, Fun):
        expr = expr.body
    return isinstance(expr, Match)


class Env:
    def __init__(self, log):
        self.types = {}
        self.data = {}
        self.defs = {}
        self.locals = set()
        self.log = log
        self.emit = False

    def lookup(self, name, scope, pos):
        if name in scope:
            return scope[name], "a local name"
        if name in self.types:
            return self.types[name], "a declaration"
        raise ProofError(f"'{name}' is not available here", pos)

    def new_local(self, name, visible, pos):
        """Add name to the names visible here. '_' is the unused arrow name."""
        if name == "_":
            return visible
        if name in visible or name in self.types:
            raise ProofError(f"'{name}' is already in use", pos)
        self.locals.add(name)
        return visible | {name}

    def check_names(self, expr, visible):
        """Reject a binder that repeats a visible name. Do not resolve uses."""
        if isinstance(expr, (Fun, Arrow)):
            self.check_names(expr.domain, visible)
            nxt = self.new_local(expr.param, visible, expr.pos)
            self.check_names(expr.body, nxt)
        elif isinstance(expr, Let):
            self.check_names(expr.domain, visible)
            self.check_names(expr.value, visible)
            nxt = self.new_local(expr.name, visible, expr.pos)
            self.check_names(expr.body, nxt)
        elif isinstance(expr, Match):
            for case in expr.cases:
                seen = set(visible)
                for binder in case.params + case.rec_names:
                    seen = self.new_local(binder, seen, case.pos)
                self.check_names(case.body, seen)
        elif isinstance(expr, Expr):
            for child in children(expr):
                self.check_names(child, visible)

    def naming(self, name, ty, pos, *, data=False):
        """A data type is single-cap. Every other user name is lowercase.

        The check looks at the name, not at the type. TYPE and PROP are
        keywords, so a name written beside them is lowercase unless it
        is the name of a DATA declaration.
        """
        norm = normalize(ty, self, explain=False)
        if data:
            ok = CAPITAL.match(name)
            shape = "Capitalised (1+ letters)"
        else:
            ok = LOWER.match(name)
            shape = "all lowercase"
        if not ok:
            raise ProofError(f"'{name}' should be {shape}", pos)
        return norm

    def bind(self, scope, name, ty, pos):
        """Return scope extended with name : ty. '_' is stored and not checked."""
        if name != "_":
            self.naming(name, ty, pos)
        out = dict(scope)
        out[name] = ty
        return out

    def declare_global(self, name, ty, pos, *, data=False):
        if name in self.types or name in self.locals:
            raise ProofError(f"'{name}' is already in use", pos)
        self.naming(name, ty, pos, data=data)
        self.types[name] = ty

    def declare_type(self, name, ctors, pos):
        """Register a data type and its constructors. Raises on a bad field."""
        self.declare_global(name, TYPE, pos, data=True)
        self.data[name] = {}
        for ctor, field_types, at in ctors:
            ty = Var(name, pos=at)
            expr_fields = []
            for field_name in reversed(field_types):
                if field_name not in self.data:
                    raise ProofError("unknown data type " + field_name, at)
                field_expr = Var(field_name, pos=at)
                if not strictly_positive(name, field_expr):
                    raise ProofError(f"non-positive {name} in {ctor}", at)
                expr_fields.insert(0, field_expr)
                ty = Arrow("_", field_expr, ty, pos=at)
            self.declare_global(ctor, ty, at)
            self.data[name][ctor] = expr_fields
        if not _has_base(self.data[name], name):
            raise ProofError(f"no data of type {name} built", pos)

    def data_rows(self):
        rows = [("type", "constructors")]
        for name, ctors in self.data.items():
            bits = []
            for ctor, fields in ctors.items():
                if fields:
                    shown = ", ".join(text(field) for field in fields)
                    bits.append(f"{ctor}({shown})")
                else:
                    bits.append(ctor)
            rows.append((name, " | ".join(bits)))
        return rows

    def def_rows(self):
        rows = [("name", "type")]
        for name in self.defs:
            rows.append((name, text(self.types[name])))
        return rows


def _has_base(ctors, name):
    """Some constructor has no field whose head is name."""
    for fields in ctors.values():
        if all(head_name(field) != name for field in fields):
            return True
    return False


# ------------------------------------------------------------------------
# Stage prove. Each typing rule is one function.
# ------------------------------------------------------------------------

def assume_smaller(scrutinee, part, goal, rec_name, pos):
    """The goal, with the scrutinee replaced by one smaller field.

    This is the type of a WITH name. `part` is that field's name.
    """
    assumed = subst(goal, {scrutinee: Var(part, pos=pos)})
    note = f"{rec_name} assumes the goal with {scrutinee} replaced by {part}"
    return assumed, note


def open_case(scrutinee, built, goal):
    """The goal of one case.

    The scrutinee is replaced by the constructor applied to the field names.
    """
    new = subst(goal, {scrutinee: built})
    note = f"in this case {scrutinee} is {text(built)}"
    return new, note


# PROP, then TYPE, then TYPE 1. An arrow that is not a proposition lives
# at the higher of its domain's sort and its result's sort.
SORT_RANK = [PROP, TYPE, BIG]


class Checker(Env):
    @contextmanager
    def quietly(self):
        """Suppress proof steps while a side question is answered.

        Asking "is this a proposition?" infers a type. That inference
        must not be written into the proof trace.
        """
        old = self.emit
        self.emit = False
        try:
            yield
        finally:
            self.emit = old

    def sort_of(self, ty, scope):
        """The sort of a type: PROP, TYPE, or TYPE 1.

        Raises when ty is not a type. Data and proofs are not types.
        TYPE 1 is a sort, but it is not itself given a further sort.
        """
        with self.quietly():
            inferred = self.infer(ty, scope)
            norm = normalize(inferred, self, explain=False)
        if not isinstance(norm, Sort):
            raise ProofError(f"'{text(ty)}' is not a type", ty.pos)
        return norm

    def is_proposition(self, ty, scope):
        """True when ty is a proposition, i.e. its sort is PROP."""
        return self.sort_of(ty, scope) == PROP

    def conclude(self, ty, scope, rule, focus, note, used=()):
        """Normalize ty. If it is a proposition and we are inside a proof,
        record that `focus` gives that proposition."""
        show = False
        if self.emit:
            with self.quietly():
                show = self.is_proposition(ty, scope)
        if show:
            norm = normalize(ty, self, explain=True, where="type of this subproof")
            self.log.stage("prove")
            self.log.step(
                rule, text(focus), text(norm), note, used,
                where="on the proof", kind="proves",
            )
            return norm
        return normalize(ty, self, explain=False)

    def infer(self, expr, scope):
        """The type of expr, synthesized from the expression itself."""
        if isinstance(expr, Sort):
            return self.rule_sort(expr)
        if isinstance(expr, Var):
            return self.rule_name(expr, scope)
        if isinstance(expr, App):
            return self.rule_apply(expr, scope)
        if isinstance(expr, Fun):
            return self.rule_function(expr, scope)
        if isinstance(expr, Let):
            return self.rule_let(expr, scope)
        if isinstance(expr, Arrow):
            return self.rule_arrow(expr, scope)
        if isinstance(expr, Eq):
            return self.rule_equation(expr, scope)
        if isinstance(expr, Refl) and expr.term is not None:
            return self.rule_refl(expr, scope)
        if isinstance(expr, Sym):
            return self.rule_sym(expr, scope)
        if isinstance(expr, Trans):
            return self.rule_trans(expr, scope)
        if isinstance(expr, Cong):
            return self.rule_cong(expr, scope)
        raise ProofError("the goal must be known here", expr.pos)

    def check(self, expr, goal, scope, where="a type being checked"):
        """Require expr to have type goal. goal is normalized first."""
        goal = normalize(goal, self, explain=self.emit, where=where)
        if isinstance(expr, Fun) and isinstance(goal, Arrow):
            self.rule_function_checked(expr, goal, scope)
            return goal
        if isinstance(expr, Let):
            self.rule_let_checked(expr, goal, scope)
            return goal
        if isinstance(expr, Refl) and expr.term is None:
            self.rule_refl_goal(expr, goal, scope)
            return goal
        if isinstance(expr, Match):
            self.rule_match(expr, goal, scope)
            return goal
        found = self.infer(expr, scope)
        if not same(found, goal):
            raise ProofError(
                f"this proves {text(found)}, but the goal is {text(goal)}",
                expr.pos,
            )
        return goal

    def rule_sort(self, expr):
        """PROP : TYPE, and TYPE : TYPE 1. TYPE 1 has no type here."""
        if expr == BIG:
            raise ProofError("that type is too big", expr.pos)
        if expr == PROP:
            return TYPE
        return BIG

    def rule_name(self, expr, scope):
        """A name stands for the type stored under that name."""
        ty, origin = self.lookup(expr.name, scope, expr.pos)
        if origin == "a local name" and self.is_proposition(ty, scope):
            how = "an assumption"
        else:
            how = origin
        return self.conclude(
            ty, scope, "rule_name", expr, f"{expr.name} is {how}"
        )

    def rule_apply(self, expr, scope):
        """Apply a function. The argument must have the domain as its type,
        and the result is the arrow's body with the parameter replaced."""
        fun_ty = self.infer(expr.fun, scope)
        if not isinstance(fun_ty, Arrow):
            raise ProofError(f"'{text(expr.fun)}' is not a function", expr.pos)
        self.check(expr.arg, fun_ty.domain, scope, where="the argument")
        result = subst(fun_ty.body, {fun_ty.param: expr.arg})
        return self.conclude(
            result, scope, "rule_apply", expr,
            f"the argument has type {text(fun_ty.domain)}",
        )

    def rule_function(self, expr, scope):
        """Infer FUN (x : A) => body as the arrow (x : A) -> (type of body)."""
        self.sort_of(expr.domain, scope)
        domain = normalize(expr.domain, self, explain=self.emit, where="the domain")
        inner = self.bind(scope, expr.param, domain, expr.pos)
        body_ty = self.infer(expr.body, inner)
        arrow = Arrow(expr.param, expr.domain, body_ty, pos=expr.pos)
        return self.conclude(
            arrow, scope, "rule_function", expr,
            f"the body gives the result for an arbitrary {expr.param}",
        )

    def rule_function_checked(self, expr, goal, scope):
        """Check a function against a known arrow.

        The domain must match. The body is checked against the arrow's
        result, with the arrow's parameter renamed to the function's
        parameter so the body can use the name the user wrote.
        """
        self.sort_of(expr.domain, scope)
        domain = normalize(expr.domain, self, explain=self.emit, where="the domain")
        if not same(domain, goal.domain):
            raise ProofError(
                f"the function takes {text(domain)}, but the goal takes {text(goal.domain)}",
                expr.pos,
            )
        inner = self.bind(scope, expr.param, goal.domain, expr.pos)
        body_goal = subst(goal.body, {goal.param: Var(expr.param, pos=expr.pos)})
        self.check(expr.body, body_goal, inner, where="the function body")
        result = Arrow(expr.param, goal.domain, body_goal, pos=expr.pos)
        self.conclude(
            result, scope, "rule_function_checked", expr,
            f"the body proves the result for an arbitrary {expr.param}",
        )

    def rule_let(self, expr, scope):
        """Infer LET x : A BE v IN body.

        x is available in the body at type A. In the resulting type, x
        is replaced by v. The body expression itself is not rewritten.
        """
        self.sort_of(expr.domain, scope)
        domain = normalize(expr.domain, self, explain=self.emit, where="the let type")
        self.check(expr.value, domain, scope, where="the let value")
        inner = self.bind(scope, expr.name, domain, expr.pos)
        body_ty = self.infer(expr.body, inner)
        result = subst(body_ty, {expr.name: expr.value})
        return self.conclude(
            result, scope, "rule_let", expr,
            f"in the type of the body, {expr.name} is replaced by its value",
        )

    def rule_let_checked(self, expr, goal, scope):
        """Check LET x : A BE v IN body against a known goal.

        v must have type A. Then x is replaced by v in the body, and
        that rewritten body is checked against the same goal. x is not
        added to the scope: after the replacement the body no longer
        needs it. This is why a bare REFL inside the body still sees
        the goal.
        """
        self.sort_of(expr.domain, scope)
        domain = normalize(expr.domain, self, explain=self.emit, where="the let type")
        self.check(expr.value, domain, scope, where="the let value")
        rewritten = subst(expr.body, {expr.name: expr.value})
        if self.emit and text(rewritten) != text(expr.body):
            self.log.stage("prove")
            self.log.step(
                "rule_let_checked", text(expr.body), text(rewritten),
                f"{expr.name} is replaced by its value in the body",
                where="the let",
            )
        self.check(rewritten, goal, scope, where="the let body")

    def rule_arrow(self, expr, scope):
        """The sort of an arrow.

        If the result is a proposition, the whole arrow is a proposition.
        That is why P -> Q can be a theorem. Otherwise the arrow lives
        at the higher of the two sorts. The sort PROP itself has type TYPE,
        so PROP -> PROP is not a proposition: its result's sort is TYPE.
        """
        left = self.sort_of(expr.domain, scope)
        domain = normalize(expr.domain, self, explain=self.emit, where="the domain")
        inner = dict(scope)
        inner[expr.param] = domain
        right = self.sort_of(expr.body, inner)
        if right == PROP:
            return PROP
        if SORT_RANK.index(left) >= SORT_RANK.index(right):
            return left
        return right

    def rule_equation(self, expr, scope):
        """lhs = rhs is a proposition when both sides are data of one type."""
        left_ty = self.infer(expr.lhs, scope)
        if self.sort_of(left_ty, scope) != TYPE:
            raise ProofError("only data can be compared with =", expr.pos)
        self.check(expr.rhs, left_ty, scope, where="the right side")
        return PROP

    def as_equation(self, proof, scope):
        """The equation that `proof` proves."""
        eq = self.infer(proof, scope)
        if not isinstance(eq, Eq):
            raise ProofError(f"expected an equation, got {text(eq)}", proof.pos)
        return eq

    def rule_refl(self, expr, scope, focus=None):
        """REFL(term) proves term = term, when term is data."""
        if expr.term is None:
            raise ProofError("the goal must be known here", expr.pos)
        eq = Eq(expr.term, expr.term, pos=expr.pos)
        self.sort_of(eq, scope)
        return self.conclude(
            eq, scope, "rule_refl", focus or expr,
            "both sides are the same data",
        )

    def rule_refl_goal(self, expr, goal, scope):
        """Bare REFL uses the goal. The goal must be an equation x = x."""
        if not isinstance(goal, Eq):
            raise ProofError("REFL needs an equation as its goal", expr.pos)
        proved = self.rule_refl(Refl(goal.lhs, pos=expr.pos), scope, focus=expr)
        if not same(proved, goal):
            raise ProofError(
                f"REFL proves {text(proved)}, but the goal is {text(goal)}",
                expr.pos,
            )

    def rule_sym(self, expr, scope):
        """SYM turns a proof of a = b into a proof of b = a."""
        eq = self.as_equation(expr.proof, scope)
        rev = Eq(eq.rhs, eq.lhs, pos=expr.pos)
        return self.conclude(
            rev, scope, "rule_sym", expr, "the two sides are swapped"
        )

    def rule_trans(self, expr, scope):
        """TRANS turns a = b and b = c into a = c. The middles must match."""
        left = self.as_equation(expr.left, scope)
        right = self.as_equation(expr.right, scope)
        if not same(left.rhs, right.lhs):
            raise ProofError(
                "TRANS: the right side of the first proof is "
                f"{text(left.rhs)}, the left side of the second is {text(right.lhs)}",
                expr.pos,
            )
        return self.conclude(
            Eq(left.lhs, right.rhs, pos=expr.pos),
            scope, "rule_trans", expr,
            "the shared middle drops out",
        )

    def rule_cong(self, expr, scope):
        """CONG(f, proof of a = b) proves f(a) = f(b).

        f's result must not mention f's input. A result that mentions
        the input is a dependent function, and congruence does not apply.
        """
        fun_ty = self.infer(expr.fn, scope)
        if not (
            isinstance(fun_ty, Arrow)
            and fun_ty.param not in free_vars(fun_ty.body)
        ):
            raise ProofError(
                "CONG needs a function whose result does not mention the input",
                expr.pos,
            )
        eq = self.as_equation(expr.eq, scope)
        self.check(eq.lhs, fun_ty.domain, scope, where="the left side")
        out = Eq(
            App(expr.fn, eq.lhs, pos=expr.pos),
            App(expr.fn, eq.rhs, pos=expr.pos),
            pos=expr.pos,
        )
        self.sort_of(out, scope)
        return self.conclude(
            out, scope, "rule_cong", expr,
            "the function is applied to both sides",
            used=(f"{text(expr.fn)} : {text(fun_ty)}",),
        )

    def rule_match(self, expr, goal, scope):
        """Check a match against a goal.

        The scrutinee is a local name whose type is a data type. There
        is one case for each constructor. Any local name whose type
        mentions the scrutinee, other than the scrutinee itself, is
        hidden in the cases. The goal may not mention a hidden name.
        """
        scrutinee = expr.scrutinee
        found = scope.get(scrutinee)
        if not (isinstance(found, Var) and found.name in self.data):
            raise ProofError(
                "MATCH needs a local name whose type is a data type", expr.pos
            )
        ctors = self.data[found.name]
        got = sorted(case.ctor for case in expr.cases)
        if got != sorted(ctors):
            raise ProofError(
                "the cases must be exactly the constructors of " + found.name,
                expr.pos,
            )
        hidden = {scrutinee}
        growing = True
        while growing:
            growing = False
            for name, item_ty in scope.items():
                if name not in hidden and free_vars(item_ty) & hidden:
                    hidden.add(name)
                    growing = True
        extra = sorted(hidden - {scrutinee})
        if extra and self.emit:
            self.log.say("")
            self.log.say(
                "hidden in every case  " + ", ".join(extra)
                + f"  (their types mention {scrutinee})"
            )
        blocked = sorted(free_vars(goal) & set(extra))
        if blocked:
            named = ", ".join(blocked)
            depends = "type depends" if len(blocked) == 1 else "types depend"
            raise ProofError(
                f"the goal mentions {named}, whose {depends} on {scrutinee}",
                expr.pos,
            )
        for case in expr.cases:
            self._one_case(expr, case, goal, scope, hidden, ctors)
        if self.emit:
            self.conclude(
                goal, scope, "rule_match", expr,
                "every constructor has a proof of the goal",
            )

    def _one_case(self, expr, case, goal, scope, hidden, ctors):
        """Check one branch. WITH names assume the goal for a smaller field."""
        field_types = ctors[case.ctor]
        if len(case.params) != len(field_types):
            raise ProofError(
                f"{case.ctor} takes {len(field_types)} field(s), "
                f"not {len(case.params)}",
                case.pos,
            )
        inner = {name: ty for name, ty in scope.items() if name not in hidden}
        built = Var(case.ctor, pos=case.pos)
        for field_name, field_ty in zip(case.params, field_types):
            inner = self.bind(inner, field_name, field_ty, case.pos)
            built = App(built, Var(field_name, pos=case.pos), pos=case.pos)
        smaller = recursive_fields(case, self.data)
        if len(case.rec_names) > len(smaller):
            raise ProofError(
                "too many WITH names for the recursive fields", case.pos
            )
        prelude = []
        for rec_name, part in zip(case.rec_names, smaller):
            assumed, note = assume_smaller(
                expr.scrutinee, part, goal, rec_name, case.pos
            )
            inner = self.bind(inner, rec_name, assumed, case.pos)
            if text(assumed) != text(goal):
                prelude.append(("assume_smaller", text(goal), text(assumed), note))
        case_goal, note = open_case(expr.scrutinee, built, goal)
        if text(case_goal) != text(goal):
            prelude.append(("open_case", text(goal), text(case_goal), note))
        title = f"case {expr.scrutinee} = {text(built)}"
        self.prove(
            case.body, case_goal, inner, title, case.rec_names, prelude=prelude
        )

    def prove(self, proof, goal, scope, title, assumptions=(), prelude=()):
        """Check proof against goal and, when the goal is a proposition,
        record the rewrite from the proof down to that proposition."""
        if not self.is_proposition(goal, scope):
            self.log.stage("prove")
            self.log.say(title)
            self.log.say(f"  body   {text(proof)}")
            self.log.say(f"  needs  {text(goal)}")
            self.check(proof, goal, scope)
            self.log.say("  ok")
            return
        self.log.stage("prove")
        self.log.say("")
        self.log.say(title)
        for rule, before, after, note in prelude:
            where = "an assumption" if rule == "assume_smaller" else "on the goal"
            self.log.step(rule, before, after, note, where=where)
        self._scope_table(scope, assumptions)
        self.log.say("goal   " + text(goal))
        self.log.say("proof  " + text(proof))
        self.log.push()
        old = self.emit
        self.emit = True
        try:
            self.check(proof, goal, scope, where="on the goal")
        finally:
            self.emit = old
            self.log.pop()
        final = normalize(goal, self, explain=False)
        self.log.say("same   " + text(final))

    def _scope_table(self, scope, assumptions):
        assumed = set(assumptions)
        rows = [("name", "type", "kind")]
        for name, ty in scope.items():
            if name == "_":
                continue
            shown = text(normalize(ty, self, explain=False))
            # A name is an assumption when its type is a proposition
            # (a hypothesis, or a WITH name). Other names are data or types.
            if name in assumed or self.is_proposition(ty, scope):
                kind = "assumption"
            else:
                kind = "local"
            rows.append((name, shown, kind))
        if len(rows) > 1:
            self.log.table("in scope", rows)


# ------------------------------------------------------------------------
# Runner. One declaration at a time, in the order the stages run.
# ------------------------------------------------------------------------

def format_error(err, lines):
    line, col = err.pos if err.pos else (1, 1)
    if 1 <= line <= len(lines):
        snippet = lines[line - 1]
    else:
        snippet = ""
    caret = " " * max(0, col - 1) + "^"
    return f"{err}\n  line {line}, column {col}\n  {snippet}\n  {caret}"


def _signature(decl, scope, sort):
    """The stated type, wrapped in an arrow for each parameter."""
    full = decl.declared
    for name, ty, _pos in reversed(decl.params):
        full = Arrow(name, ty, full, pos=decl.pos)
    rows = [("parameter", "type")]
    for name, _ty, _pos in decl.params:
        rows.append((name, text(scope[name])))
    return full, sort, rows


def _check_match_def(decl, scope_params):
    """A definition may match one parameter, and only at the outside.

    The matched parameter's name must not occur in another parameter's
    type. A branch may not contain another match, even under a function.
    """
    body = decl.body
    names = [name for name, _ty, _pos in scope_params]
    depends = any(body.scrutinee in free_vars(ty) for _name, ty, _pos in scope_params)
    if body.scrutinee not in names or depends:
        raise ProofError(
            "a definition may match only a parameter that no other "
            "parameter's type depends on",
            body.pos,
        )
    if any(has_match(case.body) for case in body.cases):
        raise ProofError("nested MATCH in a definition", body.pos)


def check_one(ck, decl):
    """Run the stages that apply to one declaration.

    A data declaration is names only. A definition is parse, names,
    compute, then names again to store it. A theorem is parse, names,
    prove, then names again. Prove calls compute while normalizing the
    goal. Returns True when a theorem was proved.
    """
    # names. A data declaration has no body to compute or prove.
    if isinstance(decl, TypeDecl):
        ck.log.stage("names")
        ck.declare_type(decl.name, decl.ctors, decl.pos)
        ck.log.table("constructors", ck.data_rows())
        ck.log.say(f"declared  {decl.name}")
        return False

    # parse. Reprint the tree this declaration came in as.
    ck.log.reset_steps()
    ck.log.stage("parse")
    ck.log.say("parsed")
    ck.log.push()
    if decl.params:
        shown = ", ".join(f"{name} : {text(ty)}" for name, ty, _pos in decl.params)
        ck.log.say(f"{decl.kind} {decl.name}({shown})")
    else:
        ck.log.say(f"{decl.kind} {decl.name}")
    ck.log.say("stated type is  " + text(decl.declared))
    ck.log.say("body parsed as")
    ck.log.say(outline(decl.body, indent=1))
    ck.log.pop()

    # names. Put the parameters in scope and build the declaration type.
    # The name itself is stored later, after the body has succeeded.
    visible = set()
    for name, ty, pos in decl.params:
        ck.check_names(ty, visible)
        visible = ck.new_local(name, visible, pos)
    ck.check_names(decl.declared, visible)
    ck.check_names(decl.body, visible)

    scope = {}
    for name, ty, pos in decl.params:
        ck.sort_of(ty, scope)
        norm = normalize(ty, ck, explain=True, where=f"the type of {name}")
        scope = ck.bind(scope, name, norm, pos)

    sort = ck.sort_of(decl.declared, scope)
    full, _sort, rows = _signature(decl, scope, sort)
    ck.log.stage("names")
    if len(rows) > 1:
        ck.log.table("parameters", rows)
    ck.log.say(f"sort of stated type {text(decl.declared)} is  {text(sort)}")
    ck.log.say(f"declaration type is  {text(full)}")

    if decl.name in ck.types:
        raise ProofError(f"'{decl.name}' is already in use", decl.pos)

    # prove. Compute runs inside this call, on the goal.
    if decl.kind == "THEOREM":
        if sort != PROP:
            raise ProofError("a theorem must be a proposition", decl.pos)
        if len(ck.data_rows()) > 1:
            ck.log.table("data in scope", ck.data_rows())
        if len(ck.def_rows()) > 1:
            ck.log.table("definitions in scope", ck.def_rows())
        ck.log.stage("prove")
        ck.prove(decl.body, decl.declared, scope, decl.name)
    elif has_match(decl.body) and isinstance(decl.body, Match):
        _check_match_def(decl, decl.params)
        ck.log.stage("prove")
        ck.check(decl.body, decl.declared, scope)
    else:
        if decl.kind == "DEF" and has_match(decl.body):
            raise ProofError(
                "MATCH must be the whole body of a definition", decl.body.pos
            )
        ck.check(decl.body, decl.declared, scope)
        # compute. A match body is not rewritten here; its cases fire at calls.
        if not isinstance(decl.body, Match):
            ck.log.stage("compute")
            norm = normalize(decl.body, ck, explain=True, where="the body")
            if text(norm) == text(decl.body):
                ck.log.say("the body does not rewrite")
            else:
                ck.log.say("normal form  " + text(norm))

    # names again. Store the name only after the body has succeeded.
    ck.log.stage("names")
    ck.declare_global(decl.name, full, decl.pos)
    if decl.kind == "DEF":
        params = [name for name, _ty, _pos in decl.params]
        ck.defs[decl.name] = (params, decl.body)
        ck.log.say(f"defined  {decl.name}")
        return False
    ck.log.say(f"proved  {decl.name}")
    return True


def check_source(source, log=None):
    """Check one file. Returns (checker, [(theorem name, proved?)]).

    A bad data declaration or definition raises ProofError. A bad
    theorem is recorded and checking continues.
    """
    lines = source.split("\n")
    log = log or Log()
    log.say(
        "Each step is one rewrite. The name after the step number "
        "is the function that did it."
    )
    log.say("compute_* rewrites a term. rule_* turns a proof into what it proves.")
    log.say("")
    log.stage("parse")
    decls = parse(source)
    log.say(f"{len(decls)} declaration(s)")
    ck = Checker(log)
    results = []
    for decl in decls:
        log.say("")
        log.stage_name = None
        if isinstance(decl, TypeDecl):
            log.say(f"=== declaration of data  {decl.name}")
        else:
            log.say(f"=== declaration of {decl.kind.lower()}  {decl.name}")
        if isinstance(decl, ValueDecl) and decl.kind == "THEOREM":
            try:
                check_one(ck, decl)
                results.append((decl.name, True))
            except ProofError as err:
                results.append((decl.name, False))
                log.say("")
                log.say("error  " + format_error(err, lines))
            continue
        check_one(ck, decl)
    return ck, results


def main(argv):
    quiet = False
    files = []
    for arg in argv:
        if arg == "--quiet":
            quiet = True
        elif arg.startswith("-"):
            print("usage: python3 check.py [--quiet] FILE")
            return 2
        else:
            files.append(arg)
    if len(files) != 1:
        print("usage: python3 check.py [--quiet] FILE")
        return 2
    try:
        with open(files[0], "rb") as handle:
            source = handle.read().decode("ascii")
    except (OSError, UnicodeDecodeError) as err:
        print("ERROR (the file must be ASCII):", err)
        return 1

    lines = source.split("\n")
    log = Log()
    try:
        _ck, results = check_source(source, log)
    except ProofError as err:
        if not quiet:
            print(render(log), end="")
            print()
        print("error  " + format_error(err, lines))
        return 1
    except RecursionError:
        print("error  expression nested too deeply")
        return 1

    if not quiet:
        print(render(log), end="")
    else:
        for name, ok in results:
            print(("proved  " if ok else "failed  ") + name)
    if any(not ok for _name, ok in results):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
