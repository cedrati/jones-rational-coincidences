# The parity argument in Lean

[`Parity.lean`](Parity.lean) checks step 3 of the [proof](../PROOF.md). It uses Lean 4.37.0 and Mathlib. No `sorry`, no `native_decide`, no added axiom ([output](Parity.log)).

| Theorem | In words |
| --- | --- |
| `depends_only_on_matrix` | In a group where $s^{2} = (st)^{3} = 1$, two words with the same integer matrix, up to sign, have the same value |
| `fix_of_dvd` | If the lower left entry of the matrix is a multiple of $\ell$, the word is a closed walk from the home |
| `same_pieces` | The same closed walks, in the opposite order, have the same parity |
| `fractions`, `inverses` | The four words present 943/173, 943/278, 943/196 and 943/255 |
| `no_pivot_23`, `no_pivot_41` | If the numerators of all the pieces are multiples of 23 (or all of 41), the opposite order never leads from the first knot to the second. The number of pieces and their size are free |

**What Lean does not check:** steps 1, 2 and 4. In particular, the reason why the numerators must be multiples of 23, or all of 41, is a written proof (step 2).

To run it, in a project with Mathlib at the version given in [`lakefile.lean`](lakefile.lean):

```bash
cd lean && lake exe cache get && lake env lean Parity.lean
```
