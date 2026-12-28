# Deux nœuds que les deux coups n’expliquent pas

*[English version](README.md)*

**En une phrase.** En 2021, Ruth Lawrence et Ori Rosenstein ont conjecturé que deux coups expliquent tous les cas où deux nœuds rationnels ont le même polynôme de Jones. Nous donnons deux nœuds pour lesquels c’est faux.

<p align="center"><img src="figures/knots_fr.svg" alt="Dessins des nœuds rationnels 943/173 et 943/196, à 18 croisements chacun, et leur polynôme de Jones commun" width="860"></p>

| | |
| --- | --- |
| **Résultat** | Un contre-exemple à la conjecture 7.13 de [*Jones rational coincidences*](https://arxiv.org/abs/2105.13897) (arXiv, version 1) |
| **Preuve** | [**Vérifiée par Lean**](lean/README.md), contre les deux coups et pour des chaînes de toute longueur. Aussi [écrite pas à pas](PROOF.md) (en anglais) |
| **Pas un cas isolé** | En dessous de 5 000, [80 groupes de nœuds](twins/FINER.fr.md) échappent aux deux coups (un calcul, appuyé sur des théorèmes vérifiés par Lean) |
| **Un second résultat** | [Un sens d’une conjecture de 2025](denominators/README.fr.md) sur les dénominateurs des fractions quantiques, lui aussi **vérifié par Lean** |
| **Nouveau : un troisième résultat** | [Un nœud et une fraction, un même polynôme](golden/README.fr.md), chaque fois que $a^2+a\equiv1 \pmod s$, l’équation du nombre d’or. Prouvé, avec sa réciproque, et **vérifié par Lean** |
| **Relectures** | Par des IA seulement : [qui a vérifié quoi](REVIEWS.md). **Aucun humain ne l’a encore relue** |
| **Pas vérifié par Lean** | Deux théorèmes que nous citons : la formule de l’article pour le polynôme de Jones, et le théorème de Schubert |
| **Pas lu** | La version parue dans la revue, et la thèse que l’article cite, pourraient énoncer la conjecture autrement |

## La question

**Un nœud** est une boucle de ficelle fermée. Pour distinguer les nœuds, on calcule des quantités qui ne changent pas quand on déplace la ficelle. Le **polynôme de Jones** (1984) est l’une des plus connues. C’est une sorte d’empreinte digitale. Mais il arrive que deux nœuds différents aient la même empreinte.

**Les nœuds rationnels** forment la grande famille la plus simple. Chacun vient d’une fraction, par exemple 943/173. La fraction dit comment tordre les brins : sur le dessin, 943/173 donne 5 torsions, puis 2, puis 4, puis 1, 1, 2 et 3.

Quand deux nœuds rationnels ont-ils le même polynôme de Jones ? Lawrence et Rosenstein ont trouvé deux coups qui changent le nœud et gardent le polynôme.

<p align="center"><img src="figures/moves_fr.svg" alt="Le coup 1 remet les morceaux dans l’ordre inverse. Le coup 2 remplace une suite n par n étoile dans chaque bloc" width="860"></p>

Ils ont vérifié que ces coups expliquent tous les cas de déterminant inférieur à 900 (le déterminant est le nombre du haut de la fraction). Ils ont conjecturé que c’est toujours vrai. **La première paire qui échappe, dans notre recherche, est juste au-dessus : 943.**

## Pourquoi aucun coup ne marche

<p align="center"><img src="figures/plan_fr.svg" alt="Plan de la preuve : un seul coup suffirait ; le coup 1 est exclu par une parité, le coup 2 par l’absence d’un petit nœud" width="860"></p>

L’idée centrale est un jeu que l’on peut faire à la main. On écrit chaque nœud comme une liste de nombres : 6, 2, 6, 3, 2, 4 pour le premier, et 5, 6, 2, 2, 4, 4 pour le second. Chaque nombre est une série de pas vers la droite sur une règle de 23 positions. Entre deux séries, une règle fixe dit d’où repartir. Deux des pas sont marqués. On compte combien de fois on les utilise.

<p align="center"><img src="figures/parity_fr.svg" alt="Les trajets des deux nœuds sur 23 positions. Le premier utilise une fois un pas marqué, le second deux fois" width="860"></p>

C’est l’argument de la [preuve écrite](PROOF.md), pour le coup 1. La preuve Lean utilise un compte semblable, sur deux graphes plus grands, qu’aucun des deux coups ne peut changer.

Si le coup 1 reliait les deux nœuds, les deux listes seraient faites des mêmes morceaux, dans des ordres opposés, et chaque morceau serait un trajet fermé. Les deux comptes seraient alors tous les deux pairs, ou tous les deux impairs. Ce n’est pas le cas. La [preuve](PROOF.md) explique chaque mot de cet argument, et exclut le coup 2 autrement.

## À vérifier soi-même

```bash
python3 programs/certificate.py      # les parités ; aucune bibliothèque, 3 secondes
python3 programs/check_knots.py      # les deux nœuds et le coup 2 ; il faut sympy
```

| Fichier | Contenu |
| --- | --- |
| [`PROOF.md`](PROOF.md) | La preuve, en quatre étapes |
| [`programs/`](programs/README.md) | Les vérifications exactes et leurs résultats |
| [`lean/`](lean/README.md) | Le contre-exemple et la note sur les dénominateurs, vérifiés par Lean |
| [`twins/`](twins/README.md) | Cinq notes : ce qui pourrait remplacer les deux coups, et quels nœuds leur échappent |
| [`denominators/`](denominators/README.fr.md) | La note sur les fractions quantiques, et ses contrôles |
| [`census/`](census/README.md) | Toutes les coïncidences jusqu’au déterminant 20 000 (un calcul, pas une preuve) |
| [`REVIEWS.md`](REVIEWS.md) | Ce qui a été vérifié, par qui, et ce qui a été corrigé |

## Par quoi remplacer les deux coups ?

Nous avons continué, et écrit [cinq notes](twins/README.md). Leur statut est différent. L’essentiel :

- **Un théorème.** Si les nœuds $p/q$ et $p/q'$ ont le même polynôme de Jones, alors $p$ divise $(q'-q)(qq'-1)$. Donc, quand $p$ est premier, deux nœuds rationnels différents n’ont jamais le même polynôme. [Lire la note A](twins/THEOREM.fr.md). Nous n’affirmons pas qu’il est nouveau.
- **Une conjecture.** Tous les cas viendraient d’une seule brique (un morceau et le même lu à l’envers) et de deux gestes : *assembler* deux morceaux, et *retourner* l’un des deux nœuds. Cela marche pour 32 792 paires sur 32 793 en dessous de 20 000. Une paire est ouverte : 13671/2180 et 13671/3575. [Lire la note B](twins/CONJECTURE.fr.md).
- **Combien de cas échappent ?** Le même genre d’obstruction se calcule pour chaque paire. En dessous de 5 000, il y a 3 926 groupes de nœuds de même polynôme. Les deux coups en expliquent 3 846, et 80 échappent. En dessous de 20 000, au moins 965 échappent. [Lire la note C](twins/OBSTRUCTION.fr.md) et [la note E](twins/FINER.fr.md).

<p align="center"><img src="figures/factors_fr.svg" alt="Un nombre premier est un seul bloc et va dans un seul facteur : les nœuds sont les mêmes. 943 vaut 23 fois 41 : 23 divise 196 moins 173, et 41 divise 173 fois 196 moins 1, donc deux nœuds différents sont possibles" width="860"></p>

## La même idée pour une autre conjecture

Les polynômes de Jones des nœuds rationnels appartiennent à une famille plus grande : les polynômes des **fractions quantiques** (*q-deformed rationals*), introduites par Morier-Genoud et Ovsienko. Chaque fraction $a/p$ reçoit un polynôme comme dénominateur. En 2025, cinq auteurs ont [conjecturé](https://arxiv.org/abs/2403.08446) quand deux de ces dénominateurs sont égaux, pour $p$ premier. Ils ont démontré un sens. Nous démontrons l’autre, en regardant la pente du polynôme en $q=1$.

<p align="center"><img src="figures/slope_fr.svg" alt="Le polynôme de 2/7 : hauteur 7 et pente 15 en q = 1. Deux fois la pente font 30, de reste 2 modulo 7. L’inverse de 2 est 4, et 4 moins 2 font aussi 2" width="860"></p>

<p align="center"><img src="figures/chain_fr.svg" alt="Même polynôme, même pente, même reste ; donc p divise un produit de deux facteurs, et un nombre premier divise l’un d’eux" width="860"></p>

La preuve est courte, et Lean la vérifie à partir de la définition publiée. La formule de la pente était déjà connue (J. Lasker). Nous n’avons pas trouvé de preuve antérieure de la conjecture, dans une recherche limitée. [Lire la note](denominators/README.fr.md).

## Un nœud et une fraction, un même polynôme

On compare d’habitude les deux familles ci-dessus chacune avec elle-même : des nœuds avec des nœuds, des fractions avec des fractions. Ici, elles se rencontrent. Quand $a^2+a\equiv1 \pmod s$, le polynôme de Jones du nœud $s/q$, $q=-a$, **est** le dénominateur quantique de la fraction $(a-1)/s$, à une puissance de $u$ près (le tout à l'unité et au changement de variable habituels près). La condition dit que $a$ se comporte comme $1/\varphi$, l’inverse du nombre d’or, modulo $s$. Le premier cas, $s=5$, est le nœud de huit et la fraction $1/5$.

<p align="center"><img src="figures/golden_fr.svg" alt="Une matrice 2 par 2 : le polynôme de Jones du nœud est sur la diagonale, le dénominateur quantique d'une fraction sur l'antidiagonale. Quand a au carré plus a vaut 1 modulo s, ils coïncident. Exemple s = 11, a = 3 : les coefficients 1 2 2 2 2 1 1 sont les mêmes des deux côtés." width="860"></p>

Pourquoi : la condition fait de la matrice de la fraction une matrice « dorée », et la représentation garde une forme hermitienne (Squier, 1984) qui fait passer le polynôme de la diagonale à l’antidiagonale. La réciproque est vraie aussi : si les deux polynômes coïncident à $\pm u^k$ près, alors $a^2+a\equiv1$. Les deux sont **vérifiés par Lean**. Les ingrédients sont classiques ; nous n’avons pas trouvé l’énoncé lui-même, dans une recherche limitée, et nous ne prétendons pas qu’il est nouveau. [Lire la note](golden/README.fr.md). Cinq autres familles infinies de la même forme sont aussi prouvées et vérifiées par Lean ; un petit entrelacs torique y apparaît comme reste ([§6 de la note](golden/README.fr.md#6-dautres-familles-avec-un-nœud-pour-reste)). Et le théorème doré est le cas le plus simple d’une identité vraie pour toutes les fractions, elle aussi vérifiée par Lean ([§7](golden/README.fr.md#7-une-identité-pour-toutes-les-fractions-et-le-cas-doré-à-lintérieur)).

## Ce que cela ne dit pas

- Les deux coups sont des théorèmes corrects. Seule est fausse l’idée qu’ils *suffisent*.
- Les deux nœuds viennent d’un troisième coup, mais il n’est pas de nous : il découle d’un lemme du même article (lemme 6.3). Les deux coups publiés n’utilisent pas tous les cas de ce lemme.
- Nous ne connaissons pas de liste complète de coups qui soit prouvée. La note B ne donne qu’une conjecture.
- Une recherche limitée n’a trouvé aucun contre-exemple antérieur. Cela ne prouve pas qu’il n’y en a pas.

## Citer et réutiliser

Par **Olivier Cedrati**, 2026, avec Claude (Anthropic). Voir [`CITATION.cff`](CITATION.cff). Code et preuve Lean : [Apache 2.0](LICENSE). Textes, figures et données : [CC BY 4.0](LICENSE-TEXT.md).

La question vient de [Homometry](https://github.com/cedrati/Homometry), une étude des ensembles différents qui ont les mêmes distances : le même genre de question, pour des points sur une ligne. Autres projets sur la même question, deux objets différents avec la même empreinte : [Cedra](https://github.com/cedrati/cedra) (des quasicristaux de même diffraction) et [Ableton Studio MCP](https://github.com/cedrati/ableton-studio-mcp) (les rotations Cedra, en musique).

**Recherche en cours :** les notes qui ont suivi, sur les nombres composés, sont dans [`research/`](research/README.fr.md). C'est un travail en cours, non relu. On y trouve notamment : deux nœuds rationnels différents de même polynôme de Jones ont des espaces lenticulaires de même type d'homotopie mais pas de même forme (prouvé sur papier, avec un lemme vérifié par Lean), et presque toutes les coïncidences des dénominateurs quantiques viennent de trois gestes sur les fractions continues (calculé).


**Une erreur ?** [Ouvrez une « issue »](https://github.com/cedrati/jones-rational-coincidences/issues), en français ou en anglais.

**Contact :** Olivier Cedrati, [olivier@cedrati.fr](mailto:olivier@cedrati.fr)
