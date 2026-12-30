# Writing proofs: a tutorial from the ground up

A proof is an argument that a computer can check one small step at a time. This tutorial teaches you to write proofs for this checker.

## Before you start

The checker is `check.py`, in the parent of this directory. You need Python 3.10 or newer. Type the examples into a text file, say `mine.txt`, adding each new piece at the bottom, and from that parent directory run:

```text
python3 check.py mine.txt
```

Add `--quiet` to see only whether each theorem passed. Without it, the checker prints each declaration and the stages that run for it. Files must be plain ASCII. A `#` starts a comment. The pieces of this tutorial are collected in `examples/tutorial.txt`. The other files in `examples/` are separate proofs.

## 1. Data and data types

Everything you write is an **expression**, and an expression has a **type**, which says what kind of thing it is. You can invent a **data type** by listing its **constructors**, the basic ways to build its data:

```text
DATA
  Light = red | amber | green
END
```

A `Light` is `red`, `amber` or `green`, and nothing else. We write `red : Light`, meaning "`red` has type `Light`".

A data type name starts with one capital letter, then lowercase letters, digits, or `_`. Every other name you write is lowercase. Keywords are all capitals, two or more letters. `DATA` starts the declaration above, and `END` closes it. `TYPE` and `PROP` are the sorts, and you will meet them later.

A **function** takes an **argument** and gives back a result. `MATCH` says what to give back for each constructor:

```text
DEF
  next(a : Light) : Light
AS
  MATCH a
    CASE red: green
    CASE green: amber
    CASE amber: red
  END
END
```

So `next(red)` is `green`.

## 2. Your first proof

A **proposition** is a type that makes a claim, such as `next(red) = green`. A **proof** of it is an expression with that type. `THEOREM` gives a proof a name:

```text
THEOREM
  after_red : next(red) = green
PROOF
  REFL
END
```

This reads: `after_red` is the name of a proof of `next(red) = green`, and the proof is `REFL`.

`a = b` can compare **data** only: an expression whose type has sort `TYPE`. A value of a data type has that sort, and so does a function. A proof does not. `REFL` proves that the two sides are the same data. The checker first computes each side using your definitions:

```text
THEOREM
  two_steps : next(next(red)) = amber
PROOF
  REFL
END
```

## 3. Reading the output

The **goal** is the proposition you want to prove. The checker rewrites it one piece at a time, then checks the proof. `« »` marks the piece that changed. For `two_steps` the log contains:

```text
  --- stage compute

  step 1  compute_case   (on the goal)
    before  next(«next(red)») = amber
    after   next(«green») = amber

  step 2  compute_case   (on the goal)
    before  «next(green)» = amber
    after   «amber» = amber

  --- stage prove

  step 3  rule_refl   (on the proof)
    term    REFL
    gives   amber = amber
same   amber = amber
```

Each of those steps also prints `uses` and `note` lines. The `prove` banner, the goal, and the proof are printed before the compute stage shown above. `walkthrough.md` follows a whole file through parse, names, compute, and prove.

## 4. Checking every case

`(a : Light)` means "let `a` be some `Light`, we don't know which". Here `a` is a **local name**: it means something only inside this theorem.

A local name must be new where you introduce it. It cannot repeat the name of anything declared in the file, or another local name that is visible there. The same applies to names after `FUN`, `CASE`, `WITH` and in `(x : A) ->`. Separate theorems or cases may use the same local name.

```text
THEOREM
  full_cycle (a : Light) : next(next(next(a))) = a
PROOF
  MATCH a
    CASE red: REFL
    CASE amber: REFL
    CASE green: REFL
  END
END
```

`REFL` alone would fail, because `next(a)` cannot be computed while `a` is unknown. `MATCH` tries every constructor. There must be exactly one `CASE` for each.

## 5. Endlessly much data

```text
DATA
  Nat = zero | succ(Nat)
END
```

A `Nat` (natural number) is `zero`, or `succ` of another `Nat`, meaning "the next one". So `succ(zero)` is 1 and `succ(succ(zero))` is 2.

```text
DEF
  add(x : Nat, y : Nat) : Nat
AS
  MATCH y
    CASE zero: x
    CASE succ(k) WITH sum: succ(sum)
  END
END
```

Adding `zero` gives `x`. To add `succ(k)`, first add `k`, call that `sum`, then take `succ` of it. `WITH sum` names the **recursive result**: the answer for the smaller number `k`.

```text
THEOREM
  add_zero (a : Nat) : add(a, zero) = a
PROOF
  REFL
END
```

The mirror image, `add(zero, a) = a`, cannot be proved by `REFL`, because `add` looks at its second argument and `a` is unknown. Do this instead:

```text
THEOREM
  zero_add (a : Nat) : add(zero, a) = a
PROOF
  MATCH a
    CASE zero: REFL
    CASE succ(k) WITH ih: CONG(succ, ih)
  END
END
```

This is **induction**: a `MATCH` in a proof that uses `WITH`. Prove the goal for `zero`. Then, assuming it for `k`, prove it for `succ(k)`. Every `Nat` is built from `zero` by repeating `succ`, so this covers them all.

* `ih` is the **assumption**, a local name for a proof: here of `add(zero, k) = k`.
* The goal in this case is `add(zero, succ(k)) = succ(k)`, which computes to `succ(add(zero, k)) = succ(k)`.
* `CONG(succ, ih)` puts `succ` on both sides of `ih`, giving exactly that.

## 6. Building on what you proved

A theorem's name is a proof you can use. If the theorem has parameters, give it arguments: `zero_add(a)` is a proof of `add(zero, a) = a`.

| You write | If you have | It proves |
| --- | --- | --- |
| `REFL(a)` | data `a` | `a = a` |
| `SYM(p)` | `p` proves `a = b` | `b = a` |
| `TRANS(p, q)` | `p` proves `a = b`, `q` proves `b = c` | `a = c` |
| `CONG(f, p)` | a function `f` whose result does not mention its input, and `p` proves `a = b` | `f(a) = f(b)` |

```text
THEOREM
  back_to_start (a : Nat) : a = add(zero, a)
PROOF
  SYM(zero_add(a))
END

THEOREM
  add_zero_twice (a : Nat) : add(zero, add(a, zero)) = a
PROOF
  TRANS(zero_add(add(a, zero)), add_zero(a))
END
```

## 7. Implication

`p -> q` is a proposition that reads "`p` implies `q`". A proof of it is a function: give it a proof of `p`, and it gives back a proof of `q`. You write that function with `FUN`, which reads "suppose we have".

```text
THEOREM
  keep (p : PROP) : p -> p
PROOF
  FUN (h : p) => h
END
```

`p : PROP` means `p` is any proposition at all. The proof says: suppose `h` proves `p`; then `h` proves `p`.

Using an implication is using a function:

```text
THEOREM
  use (p : PROP, q : PROP) : (p -> q) -> p -> q
PROOF
  FUN (f : p -> q) => FUN (h : p) => f(h)
END

THEOREM
  add_same (a : Nat, b : Nat) : a = b -> add(zero, a) = b
PROOF
  FUN (h : a = b) => TRANS(zero_add(a), h)
END
```

## 8. When a proof fails

```text
THEOREM
  oops : zero = succ(zero)
PROOF
  REFL
END
```

The checker answers:

```text
error  REFL proves zero = zero, but the goal is zero = succ(zero)
    REFL
    ^
```

The first equation is what `REFL` proves. The second is the goal. The line and column are wherever `REFL` sits in your file.

| Message | What to check |
| --- | --- |
| this proves …, but the goal is … | Compare that proposition with the goal. Do you need `SYM` or `MATCH`? |
| not available here | Spelling, or a name used before it is declared |
| already in use | Pick a different name |
| the cases must be exactly the constructors of … | A case is missing, extra, or misnamed |
| should be Capitalised (1+ letters) / all lowercase | A `DATA` name is single-cap. Every other name you write is lowercase |

## 9. Practice

Try each before reading the answer.

1. `(a : Light) : next(next(next(next(a)))) = next(a)`
2. `(a : Nat) : add(succ(zero), a) = succ(a)`
3. `(p : PROP, q : PROP, r : PROP) : (p -> q) -> (q -> r) -> p -> r`

## Answers

```text
THEOREM
  three_more (a : Light) : next(next(next(next(a)))) = next(a)
PROOF
  MATCH a
    CASE red: REFL
    CASE amber: REFL
    CASE green: REFL
  END
END

THEOREM
  one_add (a : Nat) : add(succ(zero), a) = succ(a)
PROOF
  MATCH a
    CASE zero: REFL
    CASE succ(k) WITH ih: CONG(succ, ih)
  END
END

THEOREM
  chain (p : PROP, q : PROP, r : PROP) : (p -> q) -> (q -> r) -> p -> r
PROOF
  FUN (f : p -> q) => FUN (g : q -> r) => FUN (h : p) => g(f(h))
END
```

## Background: types, sorts and propositions

Types are expressions too, so they have types of their own:

```text
zero : Nat                  : TYPE : TYPE 1
REFL(zero) : zero = zero    : PROP : TYPE : TYPE 1
```

The second line reads: `REFL(zero)` is a proof; its type `zero = zero` is a proposition; the type of that is `PROP`; the type of `PROP` is `TYPE`. So `Nat` and `PROP` both have type `TYPE`.

A **sort** is a type of types. This checker has three: `PROP`, `TYPE` and `TYPE 1`.

**Universe means exactly the same as sort.** Lean books and messages often say "universe". This tutorial says "sort" everywhere else.

## The ladder of types and sorts

Every well-typed expression sits in one level of the checker's hierarchy, with each level giving the types of the level below it.

| Level | What lives here | Examples | Notes |
| --- | --- | --- | --- |
| **0 (bottom)** | Data and proofs | `zero`, `succ(zero)`, `true`, `REFL`, `h : p` | Expressions whose types are in `PROP` or `TYPE`. |
| **1** | Propositions and data types | `Nat`, `Bool`, `a = b`, `p -> q` | Types whose sort is `PROP` or `TYPE`. |
| **2** | `PROP` and `TYPE` | `PROP`, `TYPE` | `PROP : TYPE`. `TYPE : TYPE 1`. |
| **3 (top)** | `TYPE 1` | `TYPE 1` (internal `BIG`) | The sort of `TYPE`. Cannot be written in source files. |

**Functions** sit one level below their type: `add : Nat -> Nat -> Nat` sits with data. An arrow's sort can be higher than the sort of its result, as described below. **Things outside the ladder** include declaration keywords (`DATA`, `DEF`, `THEOREM`), parser tokens, names, scopes, errors, and rewrite rules (`compute_zeta`, `compute_eta`, `compute_case`).

**Sort**
There are three `Sort` nodes: `PROP` and `TYPE` (which live at level 2) and the internal-only `TYPE 1` (at level 3). Asking for the sort (`sort_of`) succeeds on level 1 (data types and propositions) and level 2 (`PROP` and `TYPE`), and raises an error on level 0 (data and proofs) and level 3 (`TYPE 1`).

## A type and the sort `TYPE`

A **type** is an expression whose own type is a sort. The sorts are `PROP`, `TYPE`, and the internal `TYPE 1`. These are types:

* `Bool`, because `Bool : TYPE`.
* `not(not(a)) = a`, because that equation has sort `PROP`.
* `PROP`, because `PROP : TYPE`.
* `TYPE`, because `TYPE : TYPE 1`.

`not(a)` is data. `REFL` is a proof. `sort_of` rejects both. The type of `not(a)` is `Bool`, and the type of `REFL` is an equation. Neither of those is a sort.

`TYPE` is one sort, the middle rung. Each rung is the type of the rung below it:

```
PROP    :  TYPE
TYPE    :  TYPE 1
```

`TYPE 1` cannot be written in a file. Asking for its type raises "that type is too big".

A type can sit on any rung. The stated type of `not_not` is the equation `not(not(a)) = a`, and that type lives at `PROP`. `Bool` is a type that lives at `TYPE`. The log line `stated type is` prints the type. The line `sort of stated type … is` prints the rung.

## A proposition and `PROP` are different things

`zero = zero` is a **proposition**: one particular claim. `PROP` is the **sort** whose members are all the propositions. `PROP` claims nothing, so it is not a proposition and there is nothing about it to prove.

| Expression | Its type | Can it have a proof? |
| --- | --- | --- |
| `zero = zero` | `PROP` | yes, `REFL(zero)` |
| `zero = succ(zero)` | `PROP` | no, but it is still a proposition |
| `PROP` | `TYPE` | no, its members are propositions, not proofs |

People often shorten "proposition" to "a prop". This tutorial does not, because it sounds like `PROP`.

### How the sort of an arrow is chosen

In `(x : A) -> B`, if `B` is a proposition, so is the whole arrow. Otherwise the sort of the arrow is the higher of the sorts of `A` and `B`. So `Nat -> Nat` has type `TYPE`, `(x : Nat) -> x = x` has type `PROP`, and `(t : TYPE) -> t -> t` has type `TYPE 1`.

### Where this checker differs from Lean

* Lean's sorts go on for ever: `TYPE 1 : TYPE 2`, and so on. Here `TYPE 1` is the last, it has no type, and you cannot write it in a file.
* No sort has itself as its type, because that would let you prove false propositions.
* Lean treats any two proofs of the same proposition as equal. This checker has no rule for that.

