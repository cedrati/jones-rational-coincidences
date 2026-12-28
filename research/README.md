# Research in progress

> **Work in progress.** This folder is a lab notebook, not a result. It holds the raw work of 27–28 December 2026: reports written by AI agents (in French), audits, programs and data. **Nothing here has been reviewed by a human specialist.** Several statements are only computed, some are conjectures, and the notebooks contain mistakes that were found and corrected later. For the checked results, read the [main README](../README.md), the [twin notes](../twins/) and the [note on denominators](../denominators/README.md).

## What is in it

| Folder | Topic | Main report |
| --- | --- | --- |
| [`1-threshold`](1-threshold/) | Why the conjecture of Lawrence and Rosenstein first fails at 943 = 23 × 41: families and "parent" knots | [`ETAT.md`](1-threshold/ETAT.md) |
| [`2-composite-denominators`](2-composite-denominators/) | When do two q-deformed fractions with a **composite** denominator have the same polynomial? Census below 12,000, derivatives, families | [`derivees`](2-composite-denominators/derivees/REPORT.md), [`briques`](2-composite-denominators/briques/REPORT.md), [`audit`](2-composite-denominators/arbitre/AUDIT.md) |
| [`3-exact-slope`](3-exact-slope/) | The exact slope $2S'(1)=Ns+a^\ast-a$ (now published, Theorem 5), its Lean proof, the search of the literature | [`biblio`](3-exact-slope/biblio/REPORT.md), [`audit`](3-exact-slope/arbitre/AUDIT.md) |
| [`4-laws-and-gestures`](4-laws-and-gestures/) | Congruence laws, the three "gestures", the same laws for knots, a mixed type Jones = q-denominator | see below |

In `4-laws-and-gestures`: [`loi3q`](4-laws-and-gestures/loi3q/REPORT.md) and [`REPORT2`](4-laws-and-gestures/loi3q/REPORT2.md) (laws for 3q, 4q, 5q, 7q, 11q), [`orphelins`](4-laws-and-gestures/orphelins/REPORT.md) (block pumping, the family of 169), [`seuil`](4-laws-and-gestures/seuil/REPORT.md) (knots: exact slope, laws, threshold), [`cases`](4-laws-and-gestures/cases/REPORT.md) (matrices sharing an entry), [`arbitre2`](4-laws-and-gestures/arbitre2/AUDIT.md) (independent audit).

## Where things stand

| Statement | Status |
| --- | --- |
| Almost every coincidence of q-deformed denominators below 12,000 comes from three gestures: growing one digit, swapping two blocks, repeating a block. About 10 pairs remain unexplained | Computed. The identity behind each family is proved |
| Laws: for $s=3q$ ($q$ prime), unexpected coincidences exist exactly when $q\equiv\pm1$ mod 9; for $5q$, mod 25; for $4q$, mod 16 except $q=17$ | "If": proved. "Only if": certified by computation for $q<10^5$, $5\cdot10^4$, $4\cdot10^4$. Not proved for all $q$ |
| Laws for $7q$ ($\pm1,\pm2$ mod 7) and $11q$ ($\pm1,\pm2,\pm5$ mod 11) | "If": proved (with $q\ne2,5$). "Only if": computed |
| They come from swapping two blocks whose denominators are multiples of the small prime | Computed for 3 to 11. From 13 on, another mechanism dominates |
| Knots: no twins for $3r$; twins for $5r$ exactly when $r\equiv\pm1$ mod 25; $7r$: $\pm1,\pm2$ mod 7 with 5 exceptions | $3r$: proved. $5r$ "if": proved. The rest: computed |
| The coincidence of 31/169 and 44/169 belongs to an infinite family made by repeating a block | Proved (Cayley–Hamilton) and checked |
| "Golden family": if $a^2+a\equiv1$ mod $s$, a Jones polynomial equals a q-denominator | Conjecture, true in 539 of 539 cases tested |
| For knots, the tool that detects blocked pairs is empty for the factor 5 (genus 0) | Proved |
| The cut between 3, 4, 5 and 7 comes from the triangle groups (2, 3, d): finite for $d\le5$, hyperbolic for $d\ge7$ | The groups: known. The link with the laws: conjecture |

## Known mistakes, kept on purpose

- **Blocked pairs.** `1-threshold/ETAT.md` first gave 23 and 557 blocked pairs (smaller factor 17, and 23 or more). This could not be reproduced. The audit counts **12 and 367**.
- **The law for 7q** was first stated for all $q$. It is false for $q=2$ and $q=5$.
- An argument in `loi3q/REPORT.md` (§4.3) is labelled proved, but it is only sketched.
- The family statistics on blocked pairs in `seuil/REPORT.md` used a wrong count and must be redone.

## How to read it

- The reports are in French. Each claim is marked **PROUVÉ** (proved), **CALCULÉ** (computed) or **CONJECTURÉ** (conjectured).
- The programs were run in a temporary workspace. Some paths and Lean settings (`/tmp/...`) will not work as they are. The data files are given as they were produced; large ones are compressed (`.gz`).
- Questions and corrections are welcome in the [issues](https://github.com/cedrati/jones-rational-coincidences/issues).

---

*En français :* ce dossier est un **cahier de laboratoire**, pas un résultat. Il contient le travail brut des 27 et 28 décembre 2026 : rapports d'agents IA (en français), audits, programmes et données. **Aucun spécialiste humain ne l'a relu.** Beaucoup d'énoncés sont seulement calculés, certains sont des conjectures, et les erreurs trouvées ensuite sont laissées visibles (voir « Known mistakes »). Les résultats vérifiés sont dans le [README principal](../README.fr.md), les [notes sur les jumeaux](../twins/) et la [note sur les dénominateurs](../denominators/README.fr.md).
