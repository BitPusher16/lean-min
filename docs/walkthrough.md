# Walkthrough

Two walked and explained examples of running the checker. One to show end to end, and one to show all 5 computation rules.

The blocks below are the log from this checker, copied as printed.

```
python3 check.py tests/ok_eta.txt
python3 check.py examples/rules.txt
```

Run these from the directory that contains `check.py`.

`tests/ok_eta.txt` steps through the four stages in `check.py`.
`examples/rules.txt` is there so each of the five computation rules has a
step of its own. A step is named after the function that performed it.
That sentence is the first line of every log:

```
Each step is one rewrite. The name after the step number is the function that did it.
compute_* rewrites a term. rule_* turns a proof into what it proves.
```

`compute_*` and `rule_*` are functions in `check.py`, in the compute and
prove sections. `« »` marks the subexpression that step replaced.

The four stages named in `check.py` are parse, names, compute, and prove.
The log prints `--- stage parse` once, for the whole file. It then prints one
line per declaration, headed `=== declaration of data`, `=== declaration of def`, or
`=== declaration of theorem`. Inside a declaration, each run of a stage starts
with `--- stage parse`, `--- stage names`, `--- stage compute`, or `--- stage prove`.
When compute runs inside a proof, that label is indented with the steps.

`eta_id` runs all four stages. `Nat`, `id`, and `eta` do not. There are four declarations, so
the stages are stepped through four times, once per declaration. A stage
that does not run is named. A stage that runs is shown as the lines it
prints.

## ok_eta.txt

```
DATA
  Nat = zero | succ(Nat)
END

DEF
  id(x : Nat) : Nat
AS
  x
END

DEF
  eta : Nat -> Nat
AS
  FUN (x : Nat) => id(x)
END

THEOREM
  eta_id (a : Nat) : eta(a) = a
PROOF
  REFL
END
```

### Declaration `Nat`

Compute does not run. Prove does not run. Parse has already counted this
declaration and does not print its tree. The block below is the names stage.

#### names

```
=== declaration of data  Nat
--- stage names
constructors
  type  constructors
  ----  ----------------
  Nat   zero | succ(Nat)
declared  Nat
```

This is the `data` table. `zero` has no fields. `succ` has one field, of
type `Nat`. `declared  Nat` is the type being registered.

### Declaration `id`

Prove does not run. The log prints parse, then names, then compute, then
names again when the definition is registered. The first names pass puts
the parameters in scope and builds the declaration type, which is what the body
is checked and computed against. The second pass stores the name. That
store runs after the body, so `defined` is printed only once the body has
succeeded.

#### parse

```
=== declaration of def  id
--- stage parse
parsed
  DEF id(x : Nat)
  stated type is  Nat
  body parsed as
    name x
```

`parsed` reprints the tree for this declaration. `stated type is` prints the
written result type. `body parsed as` labels the outline of the body. The
outline root is `name x`, one level under that label. This body has no smaller part, so
nothing is indented under `name x`.

#### names

```
--- stage names
parameters
  parameter  type
  ---------  ----
  x          Nat
sort of stated type Nat is  TYPE
declaration type is  Nat -> Nat
```

`parameters` is the scope: `x` has type `Nat`. The stated result `Nat` has
sort `TYPE`. `declaration type is` is that result with one arrow added for the
parameter, `Nat -> Nat`.

#### compute

```
--- stage compute
the body does not rewrite
```

The body is the name `x`. No computation rule applies.

#### names

```
--- stage names
defined  id
```

`id` is now registered. Its stored body is the parsed body, `x`. That body
is quoted later, in a `uses` line, when a call of `id` is unfolded.

### Declaration `eta`

Prove does not run. The same three stages print, and names prints again at
`defined`.

#### parse

```
=== declaration of def  eta
--- stage parse
parsed
  DEF eta
  stated type is  Nat -> Nat
  body parsed as
    function x
      name Nat
      apply
        name id
        name x
```

There are no parameters, so the parsed header is `DEF eta`. The outline
root is `function x`, one level under `body parsed as`. Under it, `name Nat`
is the domain and `apply` is the call `id(x)`, with `name id` and
`name x` under the call.

#### names

```
--- stage names
sort of stated type Nat -> Nat is  TYPE
declaration type is  Nat -> Nat
```

There is no `parameters` table. The stated type is already `Nat -> Nat`,
and that is the declaration type. Its sort is `TYPE`.

#### compute

```
--- stage compute

step 1  compute_unfold   (the body)
  uses    id(x) AS x
  before  FUN (x : Nat) => «id(x)»
  after   FUN (x : Nat) => «x»
  note    id is fully applied, so the call becomes its body
normal form  FUN (x : Nat) => x
```

`(the body)` is this definition's body. `uses` quotes the body stored for
`id`. The marks cover `id(x)` only, so that call is the redex. The `FUN`
around it stays. `normal form` is the tree when no rule applies:
`FUN (x : Nat) => x`.

#### names

```
--- stage names
defined  eta
```

`eta` is registered with the parsed body, `FUN (x : Nat) => id(x)`. The
normal form above is not what gets stored. The next declaration's first
`uses` line still shows `id(x)` inside that function.

### Declaration `eta_id`

All four stages run. Compute runs in the middle of prove, because the goal
is normalized before the proof is read. The log order is parse, names,
prove, compute, prove, names.

#### parse

```
=== declaration of theorem  eta_id
--- stage parse
parsed
  THEOREM eta_id(a : Nat)
  stated type is  eta(a) = a
  body parsed as
    refl
```

The body outline is one word, `refl`, one level under `body parsed as`.

#### names

```
--- stage names
parameters
  parameter  type
  ---------  ----
  a          Nat
sort of stated type eta(a) = a is  PROP
declaration type is  (a : Nat) -> eta(a) = a
data in scope
  type  constructors
  ----  ----------------
  Nat   zero | succ(Nat)
definitions in scope
  name  type
  ----  ----------
  id    Nat -> Nat
  eta   Nat -> Nat
```

`a` is the parameter, at type `Nat`. The stated equation has sort `PROP`,
so this declaration can be a theorem. `declaration type is` wraps that equation in
an arrow for `a`.

The two tables are the environment the proof is about to read. `data in
scope` is the constructors table from `Nat`. `definitions in scope` lists
`id` and `eta` with the declaration type printed when they were defined. Their
bodies are not in this table.

#### prove

```
--- stage prove

eta_id
in scope
  name  type  kind
  ----  ----  -----
  a     Nat   local
goal   eta(a) = a
proof  REFL
```

`in scope` repeats the parameter as the local scope of the proof. `goal`
is the stated equation. `proof` is the source proof on one line.

#### compute

```
  --- stage compute

  step 1  compute_unfold   (on the goal)
    uses    eta AS FUN (x : Nat) => id(x)
    before  «eta»(a) = a
    after   «(FUN (x : Nat) => id(x))»(a) = a
    note    eta is fully applied, so the call becomes its body

  step 2  compute_unfold   (on the goal)
    uses    id(x) AS x
    before  (FUN (x : Nat) => «id(x)»)(a) = a
    after   (FUN (x : Nat) => «x»)(a) = a
    note    id is fully applied, so the call becomes its body

  step 3  compute_beta   (on the goal)
    before  «(FUN (x : Nat) => x)(a)» = a
    after   «a» = a
    note    x is replaced by the argument
```

`(on the goal)` means the rewrite is applied to the goal, not to the proof. Step 1's
`uses` line is the body stored at `defined eta`, still containing `id(x)`.
The marks cover the name `eta`, and `(a) = a` stays outside them. Step 2
marks the inner call `id(x)`. Step 3 marks the application step 2 produced,
and replaces it by `a`. The right-hand `a` of the equation stays outside
the marks in every line. The goal is now `a = a`.

#### prove

```
  --- stage prove

  step 4  rule_refl   (on the proof)
    term    REFL
    gives   a = a
    note    both sides are the same data
same   a = a
```

`term` is the source proof. `gives` is the proposition `rule_refl`
produced from the normalized goal. `same` prints that goal. The two lines
are `a = a`.

#### names

```
--- stage names
proved  eta_id
```

The theorem is registered. This is the last line of the log.

## The five rules

Each rule below is one function in the compute section of `check.py`. The log is
`python3 check.py examples/rules.txt`. The file begins with the same
`Nat` and `id` declarations as `ok_eta.txt`, so the early headers match
that run and are omitted here.

### compute_zeta

```
DEF
  pick(a : Nat) : Nat
AS
  LET x : Nat BE a IN x
END
```

```
step 1  compute_zeta   (the body)
  before  «LET x : Nat BE a IN x»
  after   «a»
  note    x is replaced by its value
normal form  a
```

The whole `LET` is inside the marks, so the whole `LET` is the redex.
`after` is the body with `x` replaced by `a`.

`IN` is part of the syntax. A `LET` is written `LET name : type BE value IN body`. `IN` separates the value from the body: here the value is `a` and the body is `x`. `compute_zeta` applies when normalization reaches a `LET`, which is what happens to this definition body. It replaces the whole `LET` by that body, with the name replaced by the value.

### compute_beta

```
DEF
  apply_id(a : Nat) : Nat
AS
  (FUN (x : Nat) => x)(a)
END
```

```
step 1  compute_beta   (the body)
  before  «(FUN (x : Nat) => x)(a)»
  after   «a»
  note    x is replaced by the argument
normal form  a
```

The same note is step 3 of `eta_id` in `tests/ok_eta.txt`.

### compute_eta

```
DEF
  succ_eta : Nat -> Nat
AS
  FUN (x : Nat) => succ(x)
END
```

```
step 1  compute_eta   (the body)
  before  «FUN (x : Nat) => succ(x)»
  after   «succ»
  note    x is applied once and does not occur in the function, so the wrapper drops away
normal form  succ
```

The marks cover the whole `FUN`. `succ` is a constructor from the
`Nat` table, so `succ(x)` has no `uses` line and is not unfolded.
`x` is the argument, and the function `succ` does not contain `x`, so
the rule returns `succ`.

In `=== declaration of def eta` of `ok_eta.txt` the marks sit on `id(x)` inside the
function, and the step is `compute_unfold`. The normal form there is
`FUN (x : Nat) => x`. The call inside the function is the redex that
gets replaced.

### compute_unfold

This is step 1 under `=== declaration of def eta` in `tests/ok_eta.txt`:

```
--- stage compute

step 1  compute_unfold   (the body)
  uses    id(x) AS x
  before  FUN (x : Nat) => «id(x)»
  after   FUN (x : Nat) => «x»
  note    id is fully applied, so the call becomes its body
normal form  FUN (x : Nat) => x
```

`uses` is the stored body. The call has one argument and `id` has one
parameter, so the parameter is replaced by that argument. Under
`=== declaration of def id` in the same file, the body is the name `x` and the log
says `the body does not rewrite`.

### compute_case

`add` is checked as a match definition. The log prints each branch
against the stated result, and it prints no computation step there:

```
DEF
  add(x : Nat, y : Nat) : Nat
AS
  MATCH y
    CASE zero: x
    CASE succ(k) WITH sum: succ(sum)
  END
END
```

```
declaration type is  Nat -> Nat -> Nat
--- stage prove
case y = zero
  body   x
  needs  Nat
  ok
case y = succ(k)
  body   succ(sum)
  needs  Nat
  ok
--- stage names
defined  add
```

`y` is still a parameter, so there is no constructor to choose. The
choice appears when a call supplies one.

```
DEF
  zero_plus(a : Nat) : Nat
AS
  add(a, zero)
END
```

```
--- stage compute

step 1  compute_case   (the body)
  uses    add(x, y) matches y
  uses    y is zero
  uses    branch zero body is x
  before  «add(a, zero)»
  after   «a»
  note    add matches on y, which starts with zero, so that branch replaces the call
normal form  a
```

`uses` names the parameter being matched, the value it has, and the
branch body. The branch body is `x`, and `x` is the argument `a`, so
`after` is `a`.

```
DEF
  one_plus(a : Nat) : Nat
AS
  add(a, succ(zero))
END
```

```
--- stage compute

step 1  compute_case   (the body)
  uses    add(x, y) matches y
  uses    y is succ(zero)
  uses    branch succ body is succ(sum)
  uses    sum stands for add(a, zero)
  before  «add(a, succ(zero))»
  after   «succ(add(a, zero))»
  note    add matches on y, which starts with succ, so that branch replaces the call

step 2  compute_case   (the body)
  uses    add(x, y) matches y
  uses    y is zero
  uses    branch zero body is x
  before  succ(«add(a, zero)»)
  after   succ(«a»)
  note    add matches on y, which starts with zero, so that branch replaces the call
normal form  succ(a)
```

On the `succ` branch the `WITH` name is the fourth `uses` line.
`sum stands for add(a, zero)`: `a` is the argument that was passed for
`x`, and `zero` is the field of `succ(zero)`. Step 1's `after` still
contains a call. Step 2 marks that call and leaves `succ(` and `)`
outside the marks. `normal form` is the tree after that second
replacement.
