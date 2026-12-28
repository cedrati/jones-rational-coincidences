# Recherche en cours

*[English version](README.md)*

> **Travail en cours. Rien dans ce dossier n'est un résultat achevé.** Ce sont les notes de travail, les programmes et les audits de la recherche qui a suivi les notes publiées. Ils ont été écrits par des agents Claude (Anthropic) sous la direction d'Olivier Cedrati, les 27 et 28 décembre 2026, et relus par des IA seulement. Chaque énoncé porte son statut : **prouvé**, **calculé** ou **conjecturé**. Les erreurs trouvées par les audits sont gardées, et signalées en tête des rapports concernés.

Les résultats publiés sont ailleurs dans ce dépôt : le contre-exemple [943](../README.fr.md), et [la note sur les dénominateurs](../denominators/README.fr.md) (la conjecture 1.2 de Kogiso et al. pour les nombres premiers, et la pente exacte, vérifiées par Lean).

## La question

Les notes publiées règlent le cas des nombres **premiers** : un nombre premier ne peut pas se partager entre deux facteurs, donc il n'y a pas de coïncidence inattendue, ni pour les nœuds (polynôme de Jones), ni pour les fractions quantiques (dénominateur quantique). Ce dossier étudie les nombres **composés**, où les facteurs peuvent se répartir, et où vit 943 = 23 × 41.

## Où en est-on

### Fractions quantiques de dénominateur composé

| Énoncé | Statut |
| --- | --- |
| Presque toutes les coïncidences viennent de trois gestes : un chiffre qui grandit, deux blocs échangés, un bloc répété | **Calculé** : toutes sauf 19 des 49 134 paires en dessous de 12 000 (une dizaine aux symétries près). Chaque famille trouvée est vérifiée par une identité exacte |
| La « formule de la case » derrière les familles, et la règle des blocs répétés (Cayley-Hamilton) | **Prouvé** |
| Loi du 3q : coïncidences si et seulement si q ≡ ±1 mod 9 (q premier) ; de même 4q (mod 16, sauf 17) et 5q (mod 25) | « Si » : **prouvé**. « Seulement si » : **calcul certifié** jusqu'à q < 100 000 (3q), 50 000 (4q), 40 000 (5q), refait deux fois. Pas prouvé pour tout q |
| Loi du 7q : q ≡ ±1, ±2 mod 7, q ∉ {2, 5} | « Si » : **prouvé**. « Seulement si » : **calculé** en dessous de 12 000 |
| 11q : q ≡ ±1, ±2, ±5 mod 11, q ∉ {2, 5}, donne toujours des coïncidences | **Prouvé**. Mais la réciproque est **fausse** : s = 4873, 5357, 7711 sont des exceptions |
| Ces lois viennent de l'échange de deux blocs dont les dénominateurs sont multiples du petit facteur | **Calculé** pour 3, 4, 5, 7, 11. À partir de 13, un autre mécanisme domine |
| La coupure entre 5 et 7 correspond aux groupes triangulaires (2, 3, d) : finis pour d ≤ 5, hyperboliques pour d ≥ 7 | Le fait sur les groupes est **classique**. Le lien avec les lois est **conjecturé** |
| Le degré et les quatre premières dérivées en q = 1 décident de l'égalité en dessous de 12 000 ; trois ne suffisent pas (premier cas 1115/3196 et 1251/3196) | **Calculé** |
| La dérivée seconde fait intervenir une somme de Dedekind de poids 4 | Une forme **prouvée**, la forme la plus simple **calculée** |
| Carrés de premiers ℓ² avec coïncidences : 13, 29, 37, 89, 97, 109… (36 premiers en dessous de 12 000) | **Calculé**. Aucune règle arithmétique trouvée |

### Nœuds (polynôme de Jones)

| Énoncé | Statut |
| --- | --- |
| Pente exacte du polynôme de Jones : une identité entre entiers, pas seulement une congruence | **Calculé** sur plus de 20 000 nœuds. Un lemme (le centrage) n'est pas prouvé |
| 3r n'a jamais de jumeaux | **Prouvé** |
| 5r a des jumeaux si et seulement si r ≡ ±1 mod 25 | « Si » : **prouvé**, par deux familles vérifiées avec deux calculs indépendants du polynôme de Jones. « Seulement si » : **calculé** (547 premiers) |
| 7r a des jumeaux si et seulement si r ≡ ±1, ±2 mod 7, sauf r = 13, 19, 29, 71, 659 | **Calculé** |
| Les surfaces de détection ont pour genre 0, 1, 6, 8, 17, 22, 35 pour b = 5, 7, 11, 13, 17, 19, 23 ; donc aucun blocage n'est possible pour b = 5 | **Prouvé** |
| Paires bloquées : 12 pour le plus petit facteur 17, 367 pour ≥ 23 (p < 20 000) | **Calculé**, après correction (voir plus bas) |
| Pourquoi les blocages commencent vers 23 | **Ouvert** |

### Entre les deux mondes

| Énoncé | Statut |
| --- | --- |
| Les deux règles (fractions et nœuds) découlent d'un seul argument sur la même matrice 2 × 2 | **Prouvé** |
| Un type mixte existe : un polynôme de Jones égal à un dénominateur quantique | **Calculé** (777 paires en dessous de 3 000) |
| « Famille dorée » : si a² + a ≡ 1 mod s, le polynôme de Jones de a égale le dénominateur quantique de a − 1 | **Conjecturé**. Aucun échec sur 539 tests, jusqu'à s = 3 000 000 |
| Aucune paire de fractions de même dénominateur n'est une paire de nœuds jumeaux | **Calculé** |

## Corrections faites par les audits

- **Paires bloquées.** Des notes antérieures donnaient 23 et 557. Ces nombres ne se reproduisent pas ; le recompte donne 12 et 367. Signalé dans `1-threshold-23/ETAT.md` et `4-laws-and-moves/seuil/REPORT.md`.
- **Loi du 7q.** D'abord énoncée « q ≡ ±1, ±2 mod 7 » : fausse pour q = 2 et 5. Corrigée dans `4-laws-and-moves/loi3q/REPORT.md`.
- **Un argument marqué prouvé** (`loi3q/REPORT.md`, § 4.3) n'est qu'esquissé.

## Contenu

| Dossier | Contenu |
| --- | --- |
| [`1-threshold-23/`](1-threshold-23/) | Premier balayage du seuil à 23, nœuds « parents », familles (27 déc.) |
| [`2-composite-denominators/`](2-composite-denominators/) | Recensement des coïncidences pour s < 12 000 (`eq12000.txt`), dérivées, familles et blocs, premier audit |
| [`3-exact-slope/`](3-exact-slope/) | Recherche bibliographique sur la pente (Lasker), audit de la pente exacte |
| [`4-laws-and-moves/`](4-laws-and-moves/) | Lois de congruence, blocs répétés (`orphelins`), seuil des nœuds (`seuil`), cases de matrices (`cases`), second audit (`arbitre2`) |

Chaque sous-dossier contient un `REPORT.md` ou un `AUDIT.md` (en français) et ses programmes. Les chemins écrits dans les rapports renvoient à l'environnement de travail où ils ont été faits ; les gros fichiers de données sont compressés (`.gz`). Les programmes sont en Python ou en C++, sans bibliothèque particulière sauf mention contraire.

## Ce qui aiderait

Une relecture par un spécialiste des fractions quantiques ou des nœuds rationnels. [Ouvrez une « issue »](https://github.com/cedrati/jones-rational-coincidences/issues), en français ou en anglais.
