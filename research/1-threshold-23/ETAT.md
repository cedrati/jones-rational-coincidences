# Seuil et familles (27 déc. 2026, brouillon, rien de publié)

> **Correction (audit du 28 déc. 2026, `4-laws-and-moves/arbitre2/AUDIT.md`).** Les comptes « 23 bloqués » et « 557 bloqués » ci-dessous ne sont pas reproductibles : le script qui les a produits est perdu. Le recompte donne **12** paires bloquées (deux orientations séparées) pour le facteur 17, et **367** pour les facteurs ≥ 23. Ne pas citer 23 et 557.

CALCULÉ (kappa comparé par sa valeur modulo 2^61-1 ; dénominateurs b<=70 seulement):
- Produits de deux premiers <20000 : plus petit facteur 5,7,11,13,19 -> 3935 jumeaux, 0 bloqué ; 17 -> 322, 23 bloqués ; >=23 -> 1067, 557 bloqués.
- 943 = premier produit de deux premiers >=23 qui a des jumeaux (667, 713, 851, 899 : aucun).
- Chaque orientation appartient à une famille (b, n, kappa). 1596 familles : 830 sans blocage, 654 toujours bloquées, 112 mixtes.
- 33795 orientations sur 35607 : kappa est celui d'un petit noeud « parent » (déterminant < 400), couple (x, x renversé).
- Pour 23 : parents 23/2, 23/3, 23/4, 23/5, 23/7. Seul 23/4 bloque (121 sur 183). 943 = famille 23/4 et famille b=41 (parent 82/23, 28 sur 28 bloqués).
- 23/4 = (6,4), le morceau qui fabrique 943.
- Premiers avant 23 : aucun de leurs propres noeuds parents (5 à 19) n'a de cas bloqué.
QUESTIONS : qu'est-ce qui distingue 23/4 de 23/7 ? Lien avec H/Ĝ_kappa simplement connexe (théorème de l'agent, note 38). Pourquoi 31 n'a-t-il pas de parent propre bloquant ?
Fichiers : small.cpp, kap.py, parent.py, /tmp/an.py

## 28 Dec. (nuit) - Conjecture 1.2 de 2403.08446 : demontree
Voir NOTE_ARITHMETIC.md, lean/Arithmetic.lean (compile, pas de sorry). Formule cle deja chez Lasker 2309.10819 Cor 6.2.
A faire avant publication : audit GPT ; citer 2403.08446, 2502.02974, 2309.10819 dans la note A ; cor. 4 de la note A deja connu.

Audit GPT 23:41 : pont Lean fait (lean/Published.lean, conjecture_1_2, prime_power, existsUnique_den) ; phrase Jones retiree de la note.
Biblio ciblee (27 dec. 23:50) : citations de KMRWY (2410.15666, 2502.02974, 2603.04295, 2603.08439, 2609.33703) et de Lasker (2408.13670, 2510.16270, 2609.10999) : aucune preuve de Conj 1.2 trouvee. Journal recompile depuis dossier vide.
Publie 47047d2 (27 dec. 23:55) : denominators/, lean, figures, note A corrigee

## 28 dec. matin - CORRECTION (arbitre2, /home/claude/note45/arbitre2/AUDIT.md)
Les comptes "23 bloques" (facteur 17) et "557 bloques" (>=23) ci-dessus ne sont PAS reproductibles (script /tmp/an.py perdu).
Recompte : paires bloquees (deux orientations DIFF) = 12 pour le facteur 17, 367 pour >=23, 1052 au total. Ne jamais citer 23/557.
Les chiffres publies (928 groupes note C, 965 note E) sont confirmes.
Publie e2e1b86 (28 dec. 10:20) : pente exacte, Exact.lean, comptage, citation Lasker corrigee
