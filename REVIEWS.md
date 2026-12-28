# Who checked what

No human has reviewed this work. We list the checks honestly, with the mistakes that they found.

| When | Who | What | Result |
| --- | --- | --- | --- |
| 27 Dec. 2026 | Two Claude agents and the main session, with separate programs | Search for an explanation of 943 by the two moves | None found. This led to the proof |
| 27 Dec. 2026 | A Claude agent asked to break the proof, with its own programs | The whole proof, read against the paper | No gap found. One sign error and several short passages, corrected. 1,500 random moves of type 1 and 600 of type 2: the tests never excluded one of them |
| 27 Dec. 2026 | ChatGPT, first audit | The whole proof, with its own computations | Confirmed the polynomials, the factors, step 4 and the abelian groups used in the first version of step 3. **Objection:** the pieces with $\alpha = 0$ were treated in one sentence |
| 27 Dec. 2026 | ChatGPT, second audit | The added text on $\alpha = 0$ | Objection withdrawn: its own example gave two mirror images, not one knot. Asked for a certificate for step 3 |
| 27 Dec. 2026 | ChatGPT, third reading | `certificate.py` | Accepted. Asked for a check of the last section against the Key Lemma: this is now `key_lemma.py` |
| 27 Dec. 2026 | Lean 4 | Step 3 | Checked, see [`lean/`](lean/README.md) |
| 27 Dec. 2026 | ChatGPT, fourth reading | The whole file on 943: it ran the four programs and read the Lean file | Confirmed. Advised to ask a specialist about the conventions, to compare with the journal version and the thesis, and to check our reading of Conjecture 7.13 |

These readers are AI models. They can share the same blind spots.

## The two notes on twins

These are [note A (theorem)](twins/THEOREM.md) and [note B (conjecture)](twins/CONJECTURE.md).

| When | Who | What | Result |
| --- | --- | --- | --- |
| 27 Dec. 2026 | A Claude agent and the main session | The theorem, the lemmas and the homology test, with two programs | Same results. One step of Lemma 3 was badly written, and was corrected |
| 27 Dec. 2026 | ChatGPT, first reading | A first version of both notes | Theorem 1 confirmed. No trivial reason found for the conjecture. Asked to state the limits of Theorem 5, and to mention that the link with Dedekind sums also needs the signature |
| 27 Dec. 2026 | ChatGPT, second reading | The corrected text | Asked for complete proofs of Lemmas 2 and 3 and of the action on homology, for the rules of the census, and for two separate notes. Done. A second census was added |
| 27 Dec. 2026 | ChatGPT, third reading | The two notes and the programs. It ran `homcheck.py`, and `verify.py` on three constructions | Proofs judged coherent; it still asked for a check of the homology part. Asked for a check of divisions by zero, of the range of exponents, and for the second homology program. Done. **It also reported an index error in `verify.py`: we could not reproduce it.** The same file accepts all the constructions, and the proposed correction is equivalent to the original line, which was hard to read. The line was rewritten |

ChatGPT did not check all the 32,792 constructions, and did not read the final version of the notes.

## The obstruction (notes C, D, E) and the Lean proof

| When | Who | What | Result |
| --- | --- | --- | --- |
| 27 Dec. 2026 | ChatGPT | First version of note C | **The program did not reproduce its own log: true.** The log mixed two versions of the program. All was computed again with one program: same 928 groups. It also asked for complete proofs for move 2 and for the elliptic points. Done |
| 27 Dec. 2026 | ChatGPT | Second version of note C | Proposed the general criterion, and asked if torsion is lost. Answer: there is none ([note D](twins/TORSION.md)). This question led to the finer test of [note E](twins/FINER.md) |
| 27 Dec. 2026 | ChatGPT | Note E | **Found a gap in the proof, at the point that we used.** The property that we claimed there is even false. New proof, checked by Lean, and the 37 pairs computed again at a regular point: same result |
| 27 Dec. 2026 | Lean 4 | The two moves, the four orientations, the criterion, chains of moves, and the counterexample 943 | Checked: see [`lean/`](lean/README.md) |
| 27 Dec. 2026 | ChatGPT | The Lean statements, compared with the paper | The type `Move` covers the two theorems, and `IsKnot` is Schubert's condition. It did not run Lean. It asked for two lemmas that link the file to the formulas of the paper. Done, in `Paper.lean`; it has not read them yet |

## The note on denominators

This is [the note on q-deformed fractions](denominators/README.md).

| When | Who | What | Result |
| --- | --- | --- | --- |
| 27 Dec. 2026 | ChatGPT, first audit | The proof and `Arithmetic.lean` | The proof is confirmed. **Objection:** the file allowed a first digit 1, which the published definition does not. Asked for a link in Lean with this definition. Done, in `Published.lean` |
| 27 Dec. 2026 | ChatGPT, second audit | `Published.lean` | No error found by reading. It could not run Lean, and asked for a complete log and a search of the literature. Done |
| 28 Dec. 2026 | A Claude agent, with its own programs | All the data, the counts and the Lean definitions | No error found. New negative result: three derivatives at $q=1$ do not determine the polynomial |
| 28 Dec. 2026 | A second Claude agent, with its own programs | Theorem 5 and its proof, and the observations of Section 6 | Confirmed, on all fractions with $s<2000$. **One law was wrong as first stated** (for $7q$): it is not in the note |
| 28 Dec. 2026 | A Claude agent | The literature on the slope | Lemma 6.1 of Lasker, read for the denominator, is Theorem 5. His Corollary 6.2 does not agree with our computations |
| 28 Dec. 2026 | Lean 4 | The three files, from an empty folder | Checked: see [`the log`](lean/compilation_denominators.log) |

## Still to do

- A review by a specialist of knots.
- A comparison with the journal version (J. Knot Theory Ramifications 34, 2025, article 2340015) and with the thesis of O. Rosenstein (Hebrew University of Jerusalem, 2021). We read only version 1 on arXiv.
- A real search of the literature. Ours was limited.
- A review of the note on denominators by a specialist of q-deformed fractions, and by the authors of the conjecture.
- The census in Lean, and the computation for the groups other than 943.
