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

Recommended starting point is docs/syntax.md, followed by docs/tutorial.md, docs/pseudocode.md, and docs/rewrites.md.

From this directory:

```text
python3 check.py examples/tutorial.txt
```

`--quiet` prints only whether each theorem passed.

I have chosen to adopt a more SQL-like syntax for readability. Have dropped the ":=" symbol, which is overloaded in other provers and hinders readability somewhat. "::=" is kept and is used only in the grammar definition.
