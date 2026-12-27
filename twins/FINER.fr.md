# Note E — Un test plus fin, et les 80 groupes sous 5 000

*[Shorter version, in English](FINER.md)* · *Olivier Cedrati et Claude (Anthropic), 27 décembre 2026.*

**Statut.** La première version contenait une erreur, trouvée par ChatGPT (partie 6). Elle est corrigée ici, et les 37 cas concernés ont été recalculés. Le théorème E1 est vérifié par Lean (`Linked.sameSmall`). Les listes viennent d'un calcul exact, qui s'appuie sur ce théorème, sur la note C et sur le recensement. Cette note ne modifie aucun résultat de la note C : elle en ajoute.

## 1. L'idée

Le test de la note C remplace le groupe $`G_\kappa`$, difficile à décrire, par un groupe plus gros, $`\Gamma_t`$. Il oublie donc une partie de l'information contenue dans le polynôme. On peut en garder davantage : on évalue la variable $`u`$ en un élément $`u_0`$ d'un petit corps fini. On obtient un groupe plus petit que $`\Gamma_t`$, qui contient encore $`G_\kappa`$.

## 2. Le groupe Γ′

Soient $`\ell`$ un nombre premier et $`u_0\in\mathbb F_\ell`$ avec $`u_0\ne0`$, $`u_0^2\ne1`$ et $`N(u_0)=(u_0-u_0^{-1})^2+1\ne0`$. (La dernière condition n'est pas nécessaire au théorème E1, mais nous l'imposons : en un point où $`N(u_0)=0`$, la représentation dégénère.) Les coefficients de $`\rho(x)`$ sont dans $`\mathbb Z[u,u^{-1},\delta^{-1}]`$, donc on peut les évaluer en $`u_0`$ ; on note $`\bar\rho(x)`$ la matrice obtenue. Soit $`(g,h)`$ le couple étudié, avec la même trace, et $`t`$ et $`\kappa=b_h/b_g`$ comme dans les notes B et C. On suppose que $`\bar b_g`$ et $`\bar b_h`$ ne sont pas nuls (ou, à défaut, les deux coefficients bas gauches). On pose $`\bar\kappa=\bar b_h/\bar b_g`$, $`\bar D=\mathrm{diag}(1,\bar\kappa)`$, et

$$\Gamma'=\lbrace x\in\Gamma_t: \bar\rho(T^txT^{-t})=\pm\bar D^{-1}\bar\rho(x)\bar D\rbrace.$$

- **C'est un sous-groupe d'indice fini :** les deux membres sont des homomorphismes en $`x`$, à valeurs dans un groupe fini.
- **Il contient $`G_\kappa`$ :** pour $`x\in G_\kappa`$, on a $`\varphi(x)=T^txT^{-t}`$ (lemme 3) et $`\rho(\varphi(x))=D^{-1}\rho(x)D`$. En multipliant par les dénominateurs $`b_g`$ et $`b_h`$ puis en évaluant en $`u_0`$, on obtient la condition.
- **Il contient $`T`$ et $`-1`$.**

> **Théorème E1.** Le théorème 5 de la note B et le théorème 11 de la note C restent vrais si l'on remplace $`\Gamma_t`$ par $`\Gamma'`$, et $`H`$ par $`H(\Gamma')`$.

*Preuve.* La preuve du théorème 5 n'utilise que ceci : le groupe contient $`T`$, $`-1`$, et, pour chaque couple compatible $`(x,y)`$ de rapport $`\kappa`$, les deux éléments $`x`$ et $`y^\tau`$. **Il n'est pas nécessaire que $`\psi`$ conserve $`\Gamma'`$ tout entier.**

1. $`x`$ est dans $`\Gamma'`$. En effet, ce groupe contient $`G_\kappa`$.
2. $`y^\tau`$ est dans $`G_\kappa`$, donc dans $`\Gamma'`$. On raisonne ici avec la vraie variable $`u`$, avant toute évaluation. Il existe une matrice diagonale $`R`$, inversible sur $`\mathbb Q(u)`$, avec $`\rho(z^\tau)=R\thinspace {}^t\rho(z)R^{-1}`$ pour tout $`z`$. En transposant $`\rho(y)=\pm D^{-1}\rho(x)D`$, on obtient $`\rho(y^\tau)=\pm D\rho(x^\tau)D^{-1}`$, c'est-à-dire $`\rho(x^\tau)=\pm D^{-1}\rho(y^\tau)D`$. Le couple $`(y^\tau,x^\tau)`$ est donc compatible, avec le même $`\kappa`$.

Ensuite, pour chaque facteur $`(x_i,y_i)`$, les éléments $`x_i`$ et $`y_i^\tau`$ ont la même classe dans $`H(\Gamma')`$ : s'ils sont de trace $`0,\pm1,\pm2`$, leurs classes sont nulles ; si c'est une brique, $`y_i^\tau=\pm T^{-i}x_iT^{i}`$, et $`T\in\Gamma'`$. On conclut en faisant le produit, comme dans le théorème 5.

Pour le théorème 11, il reste le lemme 10 : ajouter des puissances de $`T`$ remplace $`t`$ par $`t+s`$, avec $`s`$ entier, et $`D`$ par $`D\rho(T^{-s})`$, à un scalaire près. Les deux membres de la condition sont conjugués par $`\bar\rho(T^s)`$, donc $`\Gamma'`$ ne change pas. ∎

**Le calcul.** Le critère D1 s'applique à $`\Gamma'`$. Les classes de $`\Gamma'`$ sont numérotées par un couple : la classe $`\Gamma_ty_i`$, et la matrice $`\pm\bar\rho(\gamma)^{-1}\bar D\thinspace \bar\rho(T^t\gamma T^{-t})`$ si l'élément est $`\gamma y_i`$. Cette matrice ne change pas quand on multiplie $`\gamma`$ à gauche par un élément de $`\Gamma'`$, et elle détermine la classe.

## 3. Les résultats

| | Test de la note C | Test plus fin |
|---|---|---|
| Couples bloqués, sur 32 793 | 1 015 | **1 052** |
| Groupes non reliés sous 900 | 0 | 0 |
| Groupes non reliés de 900 à 4 999 | 77 | **80** |
| Groupes non reliés de 5 000 à 19 999 | 851 | **885** |

Les 37 couples nouvellement bloqués le sont au point régulier $`\ell=17`$, $`u_0=3`$, où $`N(u_0)=10`$. La première version utilisait $`\ell=13`$, $`u_0=2`$, où $`N(u_0)=0`$. Les deux calculs bloquent les mêmes 37 couples et donnent la même liste de 965 groupes.

**Sous 5 000, le tableau est complet.** Il y a 3 926 groupes de jumeaux.

- Pour 3 846 d'entre eux, notre recherche avait trouvé des coups de Lawrence et Rosenstein qui relient le groupe.
- Les **80** autres sont exactement ceux que le test plus fin bloque.

Ces deux calculs sont indépendants : l'un cherche des coups, l'autre prouve qu'il n'y en a pas. Ils se partagent les groupes sans trou ni chevauchement.

**Au total**, la conjecture 7.13 échouerait pour au moins **965 groupes** sous 20 000. Entre 5 000 et 20 000, les groupes non bloqués n'ont pas tous été reliés par des coups : là, le compte n'est qu'un minimum.

**Une régularité.** Les 37 couples nouvellement bloqués ont tous un déterminant divisible par 27. Nous n'avons pas d'explication.

**Une recherche au-delà.** Avec $`\ell=17`$, 3 361 des 3 909 couples encore non bloqués (déterminant au moins 5 000, construits avec retournement) ont été testés : aucun nouveau blocage.

## 4. Les contrôles

**Au point régulier ($`\ell=17`$, $`u_0=3`$) :**

- **Second programme** (`check37.py`, écrit séparément) : les 37 couples donnent « différentes », avec les mêmes tailles. Dix couples construits sans retournement, de même taille, donnent « même classe ».
- **Stabilité sous $`\psi`$** : pour chacun de ces 47 cas, 200 générateurs de $`\Gamma'`$ tirés au hasard sont envoyés dans $`\Gamma'`$. Aucun échec. (Ce n'est plus nécessaire à la preuve.)
- **Pas de fausse alerte** : 4 445 vrais coups et 4 566 couples construits sans retournement, aucun bloqué. Seuls les cas de petite taille ont été testés à ce point.

**Au point dégénéré ($`\ell=13`$, $`u_0=2`$)**, qui reste valable d'après la nouvelle preuve : 40 000 vrais coups et 27 405 couples construits sans retournement, aucun bloqué ; second programme d'accord sur 41 cas.

## 5. Ce que cela ne dit pas

- Le test ne trouve pas de troisième coup.
- « Non bloqué » ne veut pas dire « relié par des coups ».
- La conjecture « une brique, deux gestes » de la note B n'est ni prouvée ni touchée.
- Lean vérifie les théorèmes ([`lean/`](../lean/README.md)). Il ne vérifie ni le calcul pour ces couples, ni le recensement. Les poids explicites de la note C n'ont pas été construits pour les 37 nouveaux couples.

## 6. L'erreur de la première version

La première preuve affirmait que $`\psi`$ conserve $`\Gamma'`$, en évaluant en $`u_0`$ la relation $`\rho(x^\tau)=R\thinspace {}^t\rho(x)R^{-1}`$. ChatGPT a remarqué qu'au point utilisé, $`\ell=13`$ et $`u_0=2`$, on a $`N(u_0)=65=0`$ modulo 13 : $`R`$ n'y est plus inversible.

La remarque est juste, et plus encore : l'affirmation elle-même est **fausse** en ce point. Sur 300 générateurs de $`\Gamma'`$ tirés au hasard pour 2295, 16 sortent de $`\Gamma'`$.

La conclusion est pourtant vraie, car la preuve n'a pas besoin de cette stabilité (partie 2). Par prudence, les 37 cas ont tout de même été refaits en un point régulier.
