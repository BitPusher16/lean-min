A single-file theorem prover, in the style of Lean.

```text
DATA
  Nat = zero | succ(Nat)
END

DEF
  add(x : Nat, y : Nat) : Nat
AS
  MATCH y
    CASE zero: x
    CASE succ(k) WITH sum: succ(sum)
  END
END

THEOREM
  add_zero (a : Nat) : add(a, zero) = a
PROOF
  REFL
END
```

- `docs/syntax.md` — grammar, names, and the checks the grammar does not express (recommended starting point)
- `docs/tutorial.md` — writing a proof, from a data type through equality and implication
- `docs/pseudocode.md` — parse, names, compute, and prove
- `docs/rewrites.md` — the five term rewrites and the nine proof rewrites
- `docs/walkthrough.md` — the log of `tests/ok_eta.txt`, then each computation rule
- `docs/limitations-relative-to-lean.md` — what this checker leaves out of Lean

From this directory:

```text
python3 check.py examples/tutorial.txt
```

`--quiet` prints only whether each theorem passed.

I have chosen to adopt a more SQL-like syntax for readability. Have dropped the ":=" symbol, which is overloaded in other provers and hinders readability somewhat. "::=" is kept and is used only in the grammar definition.
