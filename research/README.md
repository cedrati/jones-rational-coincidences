# Research in progress

*[Version française](README.fr.md)*

> **Work in progress. Nothing in this folder is a finished result.** These are the working notes, programs and audits of the research that followed the published notes. They were written by Claude agents (Anthropic) under the direction of Olivier Cedrati, on 27 and 28 December 2026, and have been read by AI only. Each claim carries its status: **proved**, **computed**, or **conjectured**. Errors found by the audits are kept, and marked at the top of the reports concerned.

The published results are elsewhere in this repository: the counterexample [943](../README.md), and [the note on denominators](../denominators/README.md) (Conjecture 1.2 of Kogiso et al. for primes, the exact slope, both checked by Lean).

## The question

The published notes settle **prime** numbers: a prime cannot be shared between two factors, so there are no unexpected coincidences, for knots (Jones polynomial) or for q-deformed fractions (quantum denominator). This folder studies **composite** numbers, where the factors can be shared, and where 943 = 23 × 41 lives.

## Where things stand

### q-deformed fractions with a composite denominator

| Statement | Status |
| --- | --- |
| Almost all coincidences come from three moves: a digit that grows, two blocks swapped, a block repeated | **Computed**: all but 19 of the 49,134 pairs below 12,000 (about 10 up to symmetry). Each family found is checked by an exact identity |
| The "slot formula" behind the families, and the rule for repeated blocks (Cayley–Hamilton) | **Proved** |
| Law 3q: coincidences iff q ≡ ±1 mod 9 (q prime); same for 4q (mod 16, except 17) and 5q (mod 25) | "If": **proved**. "Only if": **certified computation** up to q < 100,000 (3q), 50,000 (4q), 40,000 (5q), checked twice. Not proved for all q |
| Law 7q: q ≡ ±1, ±2 mod 7, q ∉ {2, 5} | "If": **proved**. "Only if": **computed** below 12,000 |
| 11q: q ≡ ±1, ±2, ±5 mod 11, q ∉ {2, 5}, always gives coincidences | **Proved**. But the converse is **false**: s = 4873, 5357, 7711 are exceptions |
| These laws come from swapping two blocks whose denominators are multiples of the small factor | **Computed** for 3, 4, 5, 7, 11. From 13 on, another mechanism dominates |
| The cut between 5 and 7 matches the triangle groups (2, 3, d): finite for d ≤ 5, hyperbolic for d ≥ 7 | The group fact is **classical**. The link with the laws is **conjectured** |
| Equal degree and first four derivatives at q = 1 decide equality below **30,000**; three are not enough (first case 1115/3196 and 1251/3196). The fourth one is needed for only 96 of 3.6 million pairs | **Computed** (`5-depth`) |
| With the same degree and the same a* − a, the values at q = −1, ζ₃ and i are always equal, and at ζ₅ whenever 5 does not divide s. The cut is between 5 and 6, as in the classical fact that the normal closure of Tⁿ is Γ(n) only for n ≤ 5. At q = ζ_n, the representation has a finite image (12, 24, 48, 120 elements) exactly for n ≤ 5, by Coxeter's theorem on the triangle groups (2, 3, n) | **Computed**; the finite image is computed and classical, the infinite image for n ≥ 6 is **proved** (the golden matrix Q becomes parabolic, then hyperbolic); the explanation is a sketch (`5-depth`) |
| The second derivative involves a weight-4 Dedekind sum | One form **proved**, the simplest form **computed** |
| Squares of primes ℓ² with coincidences: 13, 29, 37, 89, 97, 109, … (36 primes below 12,000) | **Computed**. No arithmetic rule found |

### Knots (Jones polynomial)

| Statement | Status |
| --- | --- |
| Exact slope of the Jones polynomial: an integer identity, not only a congruence | **Computed** on more than 20,000 knots. One lemma (centering) is not proved |
| 3r never has twins | **Proved** |
| 5r has twins iff r ≡ ±1 mod 25 | "If": **proved**, by two families checked with two independent Jones computations. "Only if": **computed** (547 primes) |
| 7r has twins iff r ≡ ±1, ±2 mod 7, except r = 13, 19, 29, 71, 659 | **Computed** |
| The detection surfaces have genus 0, 1, 6, 8, 17, 22, 35 for b = 5, 7, 11, 13, 17, 19, 23; so no blocking is possible for b = 5 | **Proved** |
| Blocked pairs: 12 for smallest factor 17, 367 for ≥ 23 (p < 20,000) | **Computed**, after correction (see below) |
| Two different rational knots with the same Jones polynomial have double branched covers (lens spaces) that are **homotopy equivalent, preserving orientation, but not homeomorphic** (p odd). True for all 32,793 pairs of the census | **Proved** on paper, from note A and classical theorems; the arithmetic lemma ([`lean/Lens.lean`](../lean/Lens.lean)) and Theorem 1 of note A ([`lean/NoteA.lean`](../lean/NoteA.lean)) are **checked by Lean**; Whitehead and Reidemeister–Brody are not. For links (p even) the lemma is false, the conclusion only **computed** (`6-lens-spaces`) |
| The difference between the two paths always lies in the +1 part of one involution (Fricke composed with complex conjugation) | **Proved** (`7-threshold-worlds`) |
| A family whose twins stay on the line of their parent knot can never be blocked | **Proved** (`7-threshold-worlds`) |
| Blocking comes from rare families: for 23, only the parent 23/4; for 17, one family of links (34/5) | **Computed** (`7-threshold-worlds`) |
| Why blocking starts near 23, with 23/4 | **Open**: no property of the surface alone predicts it |
| Blind test of a rule frozen in advance ("a world blocks iff its +1 part is non-zero", probe c ≤ 1000): 7 of 14 blocking worlds found, no false alarm, balanced accuracy 0.75 against 0.65 for "b ≥ 23" | **Computed** (`9-prediction`). With c ≤ 5000, after the test: 12 of 14, no false alarm. With a stricter labelling (N0 = 20) the rule no longer beats the baseline (0.750 against 0.831). Still a conjecture |

### Between the two worlds

| Statement | Status |
| --- | --- |
| Both rules (fractions and knots) follow from one argument on the same 2 × 2 matrix | **Proved** |
| A mixed type exists: a Jones polynomial equal to a quantum denominator | **Computed** (777 pairs below 3,000) |
| "Golden family": if a² + a ≡ 1 mod s, the Jones polynomial of a equals the quantum denominator of a − 1, up to u; and conversely | **Proved and checked by Lean**: see [the golden note](../golden/README.md) (`8-golden`) |
| Five families of other mixed coincidences (F1 to F5): $J(\gamma_a)=u^{-1}\Sigma(\gamma_b)$, with a remainder that is a torus link $T(2,m)$ | **Proved and checked by Lean** ([`lean/F3.lean`](../lean/F3.lean), [`lean/Mech.lean`](../lean/Mech.lean), `10-families`, `11-identity`). 280 non-golden classes below 3,000 remain outside them |
| For every fraction, $P(\gamma)J(\gamma)=\Sigma(\gamma\bar\gamma)$, with a simple factor $P$; the golden family is exactly $P=-1$ | Identity **checked by Lean** ([`lean/Mech.lean`](../lean/Mech.lean)); the rest **proved** on paper (`11-identity`) |
| No pair of fractions with equal denominators is a pair of twin knots | **Computed** |

## Ideas tested and refuted

- A "Möbius effect" (equality up to a sign at roots of unity) specific to the pairs that need four derivatives: they behave like ordinary pairs.
- A cut between the square (i) and the pentagon (ζ₅): the cut is between 5 and 6.
- "Only the antisymmetric part of the surface counts" for blocking: the difference lies in the symmetric part, which is not empty from 7 on.
- No invariant of the surface alone (genus, old or new part, Fricke quotient, Hecke) predicts the threshold.

## Corrections made by the audits

- **Blocked pairs.** Earlier notes gave 23 and 557. These numbers are not reproducible; the recount gives 12 and 367. Marked in `1-threshold-23/ETAT.md` and `4-laws-and-moves/seuil/REPORT.md`.
- **Law 7q.** First stated as "q ≡ ±1, ±2 mod 7": false for q = 2 and 5. Corrected in `4-laws-and-moves/loi3q/REPORT.md`.
- **An argument marked proved** (`loi3q/REPORT.md`, § 4.3) is only sketched.

## Contents

| Folder | Content |
| --- | --- |
| [`1-threshold-23/`](1-threshold-23/) | First scan of the threshold at 23, "parent" knots, families (27 Dec.) |
| [`2-composite-denominators/`](2-composite-denominators/) | Census of coincidences for s < 12,000 (`eq12000.txt`), derivatives, families and blocks, first audit |
| [`3-exact-slope/`](3-exact-slope/) | Literature search on the slope (Lasker), audit of the exact slope |
| [`4-laws-and-moves/`](4-laws-and-moves/) | Congruence laws, repeated blocks (`orphelins`), threshold for knots (`seuil`), matrix entries (`cases`), second audit (`arbitre2`) |
| [`5-depth/`](5-depth/REPORT.md) | How many derivatives are needed, values at roots of unity |
| [`6-lens-spaces/`](6-lens-spaces/REPORT.md) | Jones twins and lens spaces; the Lean lemma is in [`lean/Lens.lean`](../lean/Lens.lean) |
| [`7-threshold-worlds/`](7-threshold-worlds/REPORT.md) | Where the difference between twin paths lives, and which families block |
| [`8-golden/`](8-golden/proof/REPORT.md) | The golden theorem: proof and programs (`proof`), independent audit (`audit`), literature search (`literature`), notes on the Lean proof (`lean`). The Lean files are in [`lean/`](../lean/) |
| [`9-prediction/`](9-prediction/REPORT.md) | Blind test of a blocking rule frozen before the test labels were computed (`rule.txt`, `frozen.sha256`) |
| [`10-families/`](10-families/REPORT.md) | Families F1, F2, F3: proof, Lean notes, independent check, negative results |
| [`11-identity/`](11-identity/REPORT.md) | The general identity, families F4 and F5, recount below 3,000, negative results |

Each subfolder has a `REPORT.md` or `AUDIT.md` (in French) and its programs. The paths written inside the reports refer to the working environment where they were made; large data files are compressed (`.gz`). The programs are in Python or C++, with no special libraries except where stated.

## What would help

A review by a specialist of q-deformed rationals or of rational knots. Please [open an issue](https://github.com/cedrati/jones-rational-coincidences/issues), in English or French.
