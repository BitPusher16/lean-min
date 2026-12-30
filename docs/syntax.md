## Notation

`::=` means "is made of". `|` separates choices. `[x]` is optional. `{x}` is zero or more. Quoted text is typed literally.

## Tokens

The file must be ASCII. Whitespace separates tokens. A comment runs from `#` to the end of the line.

```text
symbol      ::= "->" | "=>" | "(" | ")" | "," | ":" | "=" | "|"
name        ::= capitalised | lowercase
capitalised ::= "A".."Z" { "a".."z" | "0".."9" | "_" }
lowercase   ::= "a".."z" { "a".."z" | "0".."9" | "_" }
```

Reserved keywords (cannot be used as names): `DATA TYPE PROP DEF THEOREM PROOF AS FUN LET BE IN MATCH CASE WITH END REFL SYM TRANS CONG`. All-caps identifiers of 2 or more letters are rejected by `KEYWORD_RE`.

`TYPE` and `PROP` in an expression are the two sorts a file can write. `TYPE 1` is internal to the checker and cannot be written in a file.

## Grammar

```text
file        ::= { declaration }
declaration ::= "DATA" capitalised "=" constructor { "|" constructor } "END"
              | "DEF" lowercase [ parameters ] ":" plain "AS" expression "END"
              | "THEOREM" lowercase [ parameters ] ":" plain "PROOF" expression "END"

constructor ::= name [ "(" name { "," name } ")" ]
parameters  ::= "(" typed_name { "," typed_name } ")"
typed_name  ::= name ":" plain

expression  ::= match
              | "FUN" "(" typed_name ")" "=>" expression
              | "LET" typed_name "BE" expression "IN" expression
              | plain

match       ::= "MATCH" name { case } "END"
case        ::= "CASE" name [ names ] [ "WITH" name { "," name } ] ":" expression
names       ::= "(" name { "," name } ")"

plain       ::= "FUN" "(" typed_name ")" "=>" plain
              | "(" typed_name ")" "->" plain
              | equation [ "->" plain ]

equation    ::= application [ "=" application ]
application ::= atom [ "(" plain { "," plain } ")" ]
atom        ::= "(" plain ")"
              | "PROP" | "TYPE" | name
              | "REFL" [ "(" plain ")" ]
              | "SYM" "(" plain ")"
              | "TRANS" "(" plain "," plain ")"
              | "CONG" "(" plain "," plain ")"
```

Note on `expression` vs `plain`: `MATCH` and `LET` are only parsed by `expression`. Inside parentheses, function arguments, equations, arrow domains/results, or `DEF`/`THEOREM` type signatures, only `plain` is accepted.

## Names

A keyword is all capitals, two or more letters. `DATA`, `TYPE`, and `PROP` are keywords. `TYPE` and `PROP` are the sorts. They are not names.

A name introduced by `DATA` is a data type, and it is single-cap: one capital letter, then lowercase letters, digits, or `_`. `Nat` and `Bool` are data types.

Every other name the user writes is lowercase: one lowercase letter, then lowercase letters, digits, or `_`. That includes definitions, theorems, constructors, parameters, and `LET` binders. `succ`, `not_not`, `p : PROP`, and `box : TYPE` are lowercase. A user cannot write `_` as a name.

Duplicate names are rejected by the checker.

## How to read ambiguous-looking input

* `->` groups to the right: `A -> B -> C` means `A -> (B -> C)`.
* `=` binds tighter than `->`: `a = b -> c = d` means `(a = b) -> (c = d)`.
* `a = b = c` is a syntax error.
* `(` followed by a name and `:` starts a dependent arrow `(x : A) -> B`.
* `f(a, b)` is the nested application `App(App(f, a), b)`. A second argument list, such as `f(a)(b)`, is a syntax error.
* `FUN` and `LET` extend as far to the right as possible.
* `(x : A) ->` extends as far to the right as possible inside `plain`.
* In `LET x : A BE v IN body`, `v` is parsed as an `expression` up to the matching `IN`, and `body` is parsed as an `expression`.

## Restrictions

A file can match the grammar and still be rejected by `check.py`.

**Names**

* Declare before use. A `DEF` or `THEOREM` cannot mention its own name. A `DATA` field may name the type being declared. Recursion in a definition or a proof is only through `WITH` inside `MATCH`.
* The name in a `DATA` declaration is `capitalised`. Every other user name is `lowercase`.
* Keywords and 2+ letter all-caps tokens cannot be used as names. A user cannot write `_` as a name.
* No name is used twice: a local name (including `LET`, `FUN`, arrow, parameter, `CASE`, and `WITH` names) cannot repeat a global name or any other local name visible at that point. No later global declaration may reuse a name already used locally. Separate declarations, sibling `CASE` branches, or non-overlapping `LET` bindings may reuse the same local name.

**Declarations**

* Each constructor field must name an already-declared data type (or the data type being declared itself).
* Recursive occurrences of the declared type must be strictly positive (not in the domain of an arrow).
* A data type must have at least one constructor that does not take a field whose head is the data type itself (`"no data of type ... built"`).
* A `THEOREM` must state a proposition (its type must have sort `PROP`). Theorem proofs are never unfolded during computation.
* A `DEF` is unfolded only when it is applied to its full list of parameters.

**MATCH**

* It must match a local name whose type is a declared data type.
* It must include exactly one `CASE` for each constructor of that type, with the exact number of field names for each constructor.
* `WITH` may give at most one name per recursive field (a field whose result head matches the matched data type).
* The matched name is not in scope inside a `CASE`. Any local name whose type mentions that name (transitively) is hidden too. If the goal depends on one of those other names, the `MATCH` is rejected.
* When a `DEF` body is itself a `MATCH`, it must match a parameter that no other parameter's type depends on, and its case bodies must not contain `MATCH`. Wrapping that `MATCH` in `FUN` is rejected. A `MATCH` under `LET` is checked with the `LET`.

**Keywords in expressions**

* In `LET x : A BE v IN body`, `A` must be a valid **type** (an expression whose type is a sort, such as `Nat` or `PROP`), and `v` is checked against `A`. When the goal is known (`check`), `x` is substituted with `v` in `body` and checked against the goal (so goal-directed forms like bare `REFL` and `MATCH`, as well as references to `x` such as `REFL(x)`, work inside `LET` bodies). When inferring (`infer`), the resulting type is the type of `body` with `x` replaced by `v`.
* Both sides of `=` must be data of the same type (whose sort is `TYPE`).
* `REFL` without an argument requires a known equation goal. `REFL(a)` infers `a = a` if `a` is data.
* `SYM(p)` requires `p` to prove an equation `a = b`, and proves `b = a`.
* `TRANS(p, q)` requires `p` to prove `a = b` and `q` to prove `b = c` (with matching middles after normalization), and proves `a = c`.
* `CONG(f, p)` requires `f` to be a non-dependent function (its result must not mention its input name) and `p` to prove `a = b` where `a` matches `f`'s domain; it proves `f(a) = f(b)`.

## Words and their meanings

Each idea has one word, used in this document, the tutorial, the code comments, and the messages.

| Word | Meaning |
| --- | --- |
| expression | an `Expr` syntax tree (a parsed AST node such as `Var`, `App`, `Fun`, `Let`, `Match`, or `Eq`), used uniformly for data, types, propositions, and proofs |
| term | same as **expression** (an `Expr` syntax tree used uniformly for data, types, propositions, and proofs) |
| plain expression | an expression that contains no `MATCH` and no `LET` |
| type | an expression whose type is a sort (`PROP`, `TYPE`, or `TYPE 1`). This is what stands to the right of `:` in `x : t` |
| proposition | a type whose sort is `PROP` |
| `TYPE` | the sort of data types, of `PROP`, and of an arrow that is not a proposition, such as `Nat -> Nat` |
| `PROP` | the sort of propositions (statements that can be proved) |
| sort | one of the three `Sort` nodes--`PROP` (the type of propositions), `TYPE` (the type of data types, of `PROP`, and of an arrow that is not a proposition), or `TYPE 1` (internal only; the type of `TYPE`). Lean calls these universes. |
| data | an expression whose type has sort `TYPE`. In the examples, zero is data: its type is Nat |
| data type | a type declared with `DATA`. In the examples, Nat is a data type. The sort of Nat is TYPE. |
| constructor | one of the basic ways to build data, listed in a `DATA` declaration |
| field | an argument stored inside a constructor |
| proof | an expression whose type is a proposition |
| equation | a proposition of the form `a = b` comparing two pieces of data |
| theorem | a declaration that states and proves a proposition |
| definition | a declaration introduced with `DEF` |
| goal | the type an expression is being checked against |
| declaration | one `DATA`, `DEF`, or `THEOREM` |
| global name | a name introduced by a declaration, including constructors |
| local name | a name introduced by a parameter, `FUN`, `LET`, arrow, `CASE`, or `WITH` |
| parameter | a local name listed after the name in `DEF` or `THEOREM` |
| argument | a value passed to a function, such as `a` in `f(a)` |
| function | an expression whose type is an arrow |
| arrow | a function type `A -> B` or `(x : A) -> B` |
| domain | the input type of an arrow or `FUN` (the `A` in `A -> B`) |
| result | the output type of an arrow (the `B` in `A -> B`) |
| implication | an arrow from one proposition to another |
| assumption | a local name whose type is a proposition |
| body | the expression after `PROOF`, `AS`, `BE`, `=>`, `IN`, or a `CASE` colon |
| recursive result | what a `WITH` name stands for: the recursive call in a `DEF`, or the goal at the smaller field in a proof |
| induction | a `MATCH` in a proof that uses `WITH` |
| rewrite | a single simplification step in `normalize` |
| free name | a name used in an expression that is not bound inside that expression |
| keyword | a reserved all-capitals word of the language |
| rule | a typing or computation function in `check.py` |
| restriction | a condition enforced by `check.py` that the grammar alone does not express |

