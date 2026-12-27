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

## Still to do

- A review by a specialist of knots.
- A comparison with the journal version (J. Knot Theory Ramifications 34, 2025, article 2340015) and with the thesis of O. Rosenstein (Hebrew University of Jerusalem, 2021). We read only version 1 on arXiv.
- A real search of the literature. Ours was limited.
- Steps 1, 2 and 4 in Lean, and the two notes on twins.
