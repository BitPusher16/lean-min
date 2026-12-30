# Limitations Relative to Lean

This proof checker implements a compact, intentionally minimal dependent type theory with built-in structural recursion and equality primitives. While it is great for exploring core type-checking mechanics, substitution, and rewrite rules, it has significant limitations compared to a full-featured proof assistant like **Lean 4**.

---

## 1. Universe Hierarchy

* **Fixed 3-tier hierarchy:** `SORT_RANK` only contains `PROP`, `TYPE`, and `TYPE 1` (`BIG`). Attempting to form a type above `TYPE 1` fails with `"that type is too big"`.
* **No universe polymorphism:** You cannot write definitions or theorems parameterized over an arbitrary universe level `u` (e.g., `List.{u}` or `id.{u} : {α : Sort u} -> α -> α`).
* **Strict equality restriction:** Equality (`=`) requires each side's type to have sort `TYPE` (`"only data can be compared with ="`). A proposition can be compared, because its type is `PROP` and `PROP` has sort `TYPE`. A proof cannot, and neither can a type such as `Nat`, because the sort of `TYPE` is `TYPE 1`.

---

## 2. Inductive Types & Pattern Matching

* **No parameterized or indexed inductive families:** `DATA` declarations only allow simple, non-indexed data constructors whose fields reference already-declared data-type names (e.g., `Nat`, `Bool`, `List`-like monomorphic types). There are no indexed families like `Vec α n`, `Fin n`, or inductive `Eq`/`And`/`Or`/`Exists`.
* **Nested `MATCH` in a `DEF`:** When the body is itself a `MATCH`, it must match one parameter, no other parameter's type may depend on it, and a case may not contain `MATCH`. `FUN` around `MATCH` is rejected. A `MATCH` under `LET` is checked with the `LET`, and a case there may contain another `MATCH`.
* **No mutual recursion or general well-founded recursion:** Recursion is strictly structural via `WITH` bindings on the recursive fields of a single constructor. You cannot write mutually recursive functions or prove termination using a custom measure.
* **No dependent pattern matching:** In `MATCH`, the checker explicitly forbids the goal from mentioning any local variable that depends on the scrutinee (`"the goal mentions h, whose type depends on a"`). Lean supports full dependent elimination (`cases` / `induction` / equation compiler) with unification and generalization.

---

## 3. Implicit Arguments & Elaboration

* **No implicit arguments or unification:** Every argument to a `DEF`, `THEOREM`, or polymorphic function must be passed explicitly. There are no `{x : A}` implicit binders or Lean-style metavariable unification to infer arguments from context.
* **No typeclasses or canonical structures:** There is no automatic instance resolution (e.g., `Add`, `Monoid`, `Decidable`, `ToString`). Every helper operation and algebraic structure must be threaded through explicitly.
* **Limited type inference in proofs:** Bidirectional checking requires explicit annotations in many places (e.g., `FUN (x : A) => ...`, `LET x : A BE ...`).

---

## 4. Propositional Logic & Equality

* **Hardcoded equality primitives:** Equality is baked into the kernel via `=`, `REFL`, `SYM`, `TRANS`, and `CONG` rather than being defined as an inductive type with a general eliminator (`J` / `Eq.rec`).
* **No dependent congruence (`CONG`):** `CONG` requires a **non-dependent** function (`"CONG needs a function whose result does not mention the input"`). You cannot directly apply congruence to dependent functions.
* **Binary `TRANS` only:** `TRANS(p, q)` takes exactly two proofs, forcing multi-step equational proofs into deeply nested trees rather than flat `calc` blocks.
* **No built-in propositional connectives or axioms:** There is no standard library providing `And`, `Or`, `Not`, `Iff`, `Exists`, `True`, `False`, or classical axioms (like `Classical.em` or `propext` / `funext`).

---

## 5. Automation & Tactics

* **No tactic language or proof scripts:** Proofs are written directly as raw proof terms (`REFL`, `SYM`, `TRANS`, `CONG`, `MATCH`). There is nothing like Lean's `rw`, `simp`, `ring`, `omega`, `linarith`, `aesop`, or `decide`.
* **No `calc` mode or directed rewriting:** Equational reasoning requires manually constructing every `SYM` flip and `CONG` wrapper around lemmas.

---

## 6. Scale, Performance & Tooling

* **Binders keep their names.** Lean represents binders internally with de Bruijn indexes, so substitution does not rename variables to avoid capture. This checker does not. A binder is the name written in the source, and a capturing substitution renames it (`x` becomes `x_1`, and so on). Named binders are kept for simplicity.
* **Naive substitution & AST normalization:** Normalization (`normalize`) runs an innermost-first rewrite loop with a fixed limit of 10000 steps and no hash-consing, memoization, or compiled bytecode/VM.
* **No module system or namespaces:** Everything lives in a single input file with a flat global namespace (`Env.types`). There are no `import`s, `namespace`s, `section`s, or `variable` blocks.
* **No interactive language server (LSP):** Checking is batch-only via `check.py`. The default prints each declaration and the stages that run for it. `--quiet` prints only whether each theorem passed. There is no real-time infoview showing local goals and hypotheses at the cursor.

---

## Summary Table

| Feature | This Checker | Lean 4 |
| :--- | :--- | :--- |
| **Universes** | `PROP`, `TYPE`, `TYPE 1` (fixed) | Infinite cumulative hierarchy + polymorphism |
| **Inductive Types** | Simple monomorphic ADTs | Parameterized, indexed, nested, mutual |
| **Recursion** | Structural `MATCH` with `WITH` | Structural, mutual, well-founded |
| **Equality** | Built-in `=`, `REFL`, `SYM`, `TRANS`, `CONG` | Inductive `Eq` with `Eq.rec`, `calc`, `rw` |
| **Proof Style** | Explicit proof terms only | Proof terms + full tactic metaprogramming |
| **Automation** | None | `simp`, `rw`, `ring`, `omega`, `decide`, etc. |
| **Inference** | Minimal bidirectional | Implicit args, unification, typeclasses |
| **Tooling** | Single-file CLI with step traces | Modules, packages (`lake`), full LSP/infoview |