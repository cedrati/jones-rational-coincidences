# Who checked what

No human has reviewed this proof. We list the checks honestly, with the mistakes that they found.

| When | Who | What | Result |
| --- | --- | --- | --- |
| 27 Dec. 2026 | Two Claude agents and the main session, with separate programs | Search for an explanation of 943 by the two moves | None found. This led to the proof |
| 27 Dec. 2026 | A Claude agent asked to break the proof, with its own programs | The whole proof, read against the paper | No gap found. One sign error and several short passages, corrected. 1,500 random moves of type 1 and 600 of type 2: the tests never excluded one of them |
| 27 Dec. 2026 | ChatGPT, first audit | The whole proof, with its own computations | Confirmed the polynomials, the factors, step 4 and the abelian groups used in the first version of step 3. **Objection:** the pieces with $\alpha = 0$ were treated in one sentence |
| 27 Dec. 2026 | ChatGPT, second audit | The added text on $\alpha = 0$ | Objection withdrawn: its own example gave two mirror images, not one knot. Asked for a certificate for step 3 |
| 27 Dec. 2026 | ChatGPT, third reading | `certificate.py` | Accepted. Asked for a check of the last section against the Key Lemma: this is now `key_lemma.py` |
| 27 Dec. 2026 | Lean 4 | Step 3 | Checked, see [`lean/`](lean/README.md) |

These readers are AI models. They can share the same blind spots.

## Still to do

- A review by a specialist of knots.
- A comparison with the journal version (J. Knot Theory Ramifications 34, 2025, article 2340015) and with the thesis of O. Rosenstein (Hebrew University of Jerusalem, 2021). We read only version 1 on arXiv.
- A real search of the literature. Ours was limited.
- Steps 1, 2 and 4 in Lean.
