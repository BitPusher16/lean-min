# Rewrites

There are 5 term rewrites and 9 proof rewrites. They are not the same kind of step.

A term rewrite replaces one subterm with another term. `normalize` tries them innermost first, and at each node in the order zeta, beta, eta, then a definition. A sequence longer than 10000 steps stops.

A proof rewrite reads a proof node and says which proposition that node proves. The proof tree stays as evidence. The step is recorded when that proposition's sort is `PROP`. `name` and `apply` still run when the result is data, and then nothing is recorded.

`same` is alpha-equivalence. Inference accepts a proof when the proposition it gives and the goal are alpha-equivalent. The checked forms accept by checking their pieces against the goal.

## Term rewrites

### compute_zeta

```text
LET x : A BE v IN body  →  body with x replaced by v
```

`LET x : Nat BE a IN x` becomes `a`.

`LET x : Nat BE succ(zero) IN succ(x)` becomes `succ(succ(zero))`.

### compute_beta

```text
(FUN (x : A) => body)(argument)  →  body with x replaced by the argument
```

`(FUN (x : Nat) => x)(a)` becomes `a`.

`(FUN (x : Nat) => succ(x))(zero)` becomes `succ(zero)`.

### compute_eta

```text
FUN (x : A) => f(x)  →  f
    when x does not occur in f
```

`FUN (x : Nat) => succ(x)` becomes `succ`. `succ(x)` is not itself a redex, so the wrapper is the step.

`FUN (x : Bool) => not(x)` becomes `not`, given a `not` that swaps `true` and `false`. `not(x)` does not reduce, because `x` is not a constructor, so the wrapper is the step.

### compute_unfold

```text
f(arguments)  →  the body of f, with its parameters replaced
    when f is a definition, the call is fully applied,
    and the body is not a MATCH
```

`id(a)` becomes `a`, given `DEF id(x : Nat) : Nat AS x END`.

A later use of `one` becomes `succ(zero)`, given `DEF one : Nat AS succ(zero) END`. The body of `one` is already `succ(zero)` and does not rewrite. The name `one`, with no arguments, is a fully applied call.

### compute_case

```text
f(arguments)  →  that constructor's branch
    when f is a MATCH definition, the call is fully applied,
    and the matched argument starts with a constructor
```

`add(a, zero)` becomes `a`. The branch for `zero` is the parameter `x`, and that parameter is `a`.

`add(a, succ(zero))` becomes `succ(add(a, zero))`. The `succ` branch is `succ(sum)`, and `sum` stands for `add(a, zero)`. A later step can still reduce `add(a, zero)`. This example is only the first step.

## Proof rewrites

### rule_name

```text
x : p is in scope
─────────────────
x proves p
```

The body `h` of `FUN (h : p) => h` proves `p`. `h` is the assumption `h : p`.

The assumption `h : a = b` proves `a = b`. `TRANS` reads that proof by this rule.

### rule_apply

```text
f proves (x : A) -> B      argument has type A
──────────────────────────────────────────────
f(argument) proves B with x replaced by the argument
```

`drop(a)` proves `id(a) = a`. `drop` proves `(a : Nat) -> id(a) = a`, and the argument is `a`.

`f(h)` proves `q`. `f` proves `p -> q`, and `h` proves `p`.

### rule_function

```text
for an arbitrary x : A, the body proves B
──────────────────────────────────────────
FUN (x : A) => body proves (x : A) -> B
```

`FUN (h : p) => h` proves `p -> p`. The goal is already that arrow, so the logged step is `rule_function_checked`: the domain matches, and the body `h` is checked against `p`.

`(FUN (x : p) => x)` proves `(x : p) -> p` when it is read by inference, as the function being applied in `(FUN (x : p) => x)(h)`. The goal of that application is not an arrow, so this step is `rule_function`.

### rule_let

```text
value has type A      body proves B
────────────────────────────────────
LET x : A BE value IN body proves B with x replaced by value
```

The proof `LET x : Nat BE a IN REFL(x)` has goal `a = a`. The goal is known, so `rule_let_checked` replaces `x` in the body. The body becomes `REFL(a)`, which `rule_refl` accepts.

The proof `LET h : a = a BE REFL IN h` has the same goal. The checked form replaces `h` in the body by `REFL`. That `REFL` is then checked against `a = a`.

### rule_refl

```text
t is data
────────────────────
REFL(t) proves t = t
```

`REFL(zero)` proves `zero = zero`.

Bare `REFL` against `add(a, zero) = a`. The goal reduces to `a = a`. `rule_refl_goal` builds `REFL(a)`, and the logged step is `rule_refl`. `same` accepts because the goal is that equation.

### rule_sym

```text
p proves a = b
────────────────
SYM(p) proves b = a
```

`SYM(drop(a))` proves `a = id(a)`. `drop(a)` proves `id(a) = a`.

`SYM(zero_add(a))` proves `a = add(zero, a)`. `zero_add(a)` proves `add(zero, a) = a`.

### rule_trans

```text
p proves a = b      q proves b = c
───────────────────────────────────
TRANS(p, q) proves a = c
```

`TRANS(drop(a), h)` proves `id(a) = b`, given `h : a = b`. `drop(a)` proves `id(a) = a`, and `h` proves `a = b`.

`TRANS(zero_add(add(a, zero)), add_zero(a))` proves `add(zero, add(a, zero)) = a`. The first proof gives `add(zero, add(a, zero)) = add(a, zero)`. The second gives `add(a, zero) = a`.

### rule_cong

```text
f : (x : A) -> B      x does not occur in B      p proves a = b
───────────────────────────────────────────────────────────────
CONG(f, p) proves f(a) = f(b)
```

`CONG(succ, h)` proves `succ(a) = succ(b)`, given `h : a = b`.

`ih` proves `add(zero, k) = k`, and `CONG(succ, ih)` proves `succ(add(zero, k)) = succ(k)`.

### rule_match

```text
each case proves the goal opened for that constructor
──────────────────────────────────────────────────────
MATCH proves the goal
```

`MATCH a` with `REFL` in both cases proves `not(and(a, b)) = or(not(a), not(b))`. `open_case` rewrites the goal for `true` and for `false` before each `REFL`.

`MATCH a` proves `add(zero, a) = a`. The `zero` case is `REFL`. The `succ(k)` case uses `WITH ih`, and `assume_smaller` binds `ih` to the goal with `a` replaced by `k`. The case proof is `CONG(succ, ih)`.

`open_case` and `assume_smaller` run before a case is checked. They are not extra members of these two lists. `open_case` rewrites the goal. `assume_smaller` builds the type of a `WITH` name from a copy of the goal and binds that name.
