# Note D — Le critère de potentiel en général, et la question de la torsion

*[English version](TORSION.md)* · *Olivier Cedrati et Claude (Anthropic), 27 décembre 2026.*

**Statut.** Théorèmes avec preuve écrite, relus par des IA seulement. L'idée de l'énoncé général et la question de la torsion viennent de ChatGPT. Aucune nouveauté n'est annoncée (partie 4).

## 1. Le critère général

Soit $`\Gamma`$ un sous-groupe d'indice fini de $`\mathrm{PSL}_2(\mathbb Z)`$. Soit $`P`$ l'ensemble de **tous** les éléments de $`\Gamma`$ qui sont l'identité, elliptiques ou paraboliques (trace $`0,\pm1,\pm2`$). Cet ensemble est stable par conjugaison dans $`\Gamma`$. On pose

$$H(\Gamma)=\Gamma^{\mathrm{ab}}/\langle P\rangle.$$

C'est aussi l'abélianisé du quotient de $`\Gamma`$ par le sous-groupe normal engendré par $`P`$.

> **Théorème D1 (critère de potentiel).** Soit $`X=\Gamma\backslash\mathrm{PSL}_2(\mathbb Z)`$, avec la classe de base $`o`$. Soient $`g,h\in\Gamma`$, écrits comme mots en $`S,T^{\pm1}`$. Soit $`f(x)`$ le nombre algébrique de pas partant de $`x`$ dans le chemin de $`g`$, moins le même nombre pour $`h`$. Alors $`g`$ et $`h`$ ont la même classe dans $`H(\Gamma)\otimes\mathbb Q`$ si et seulement s'il existe un nombre $`n_F`$ pour chaque cycle $`F`$ de $`T`$ dans $`X`$, avec
> $$f(x)-f(xS)=n_{F(x)}-n_{F(xS)}\quad\text{pour tout }x\in X.$$

*Preuve.* Les preuves du lemme 12 et du théorème 13 de la [note C](OBSTRUCTION.fr.md) n'utilisent que trois faits : $`\Gamma`$ est d'indice fini, $`P`$ contient tous les éléments de trace $`0,\pm1,\pm2`$ de $`\Gamma`$, et le groupe entier est présenté par $`S^2=(ST)^3=1`$. Elles s'appliquent donc mot pour mot. ∎

**Attention à l'hypothèse sur $`P`$.** Si l'on ne tue qu'une partie des éléments elliptiques ou paraboliques, l'énoncé change : la somme de $`s`$ n'est plus nulle sur les cycles de $`T`$ qu'on n'a pas tués, et la torsion d'ordre 2 et 3 peut réapparaître.

**L'algorithme.** On propage les $`n_F`$ de cycle en cycle. Le coût est proportionnel à l'indice de $`\Gamma`$, plus la longueur des mots.

## 2. H n'a pas de torsion

> **Théorème D2.** $`H(\Gamma)`$ est isomorphe à $`\mathbb Z^{2g}`$, où $`g`$ est le genre de la surface compactifiée. En particulier il n'a **aucune torsion**.

*Preuve.* $`\Gamma`$ est un groupe fuchsien d'aire finie. D'après la présentation classique de Fricke et Poincaré, il est engendré par $`a_1,b_1,\ldots,a_g,b_g`$, des éléments elliptiques $`e_j`$ d'ordre $`m_j`$ et des éléments paraboliques $`c_k`$, avec pour seules relations

$$e_j^{m_j}=1,\qquad \prod_i[a_i,b_i]\prod_je_j\prod_kc_k=1.$$

De plus, tout élément elliptique ou parabolique de $`\Gamma`$ est conjugué à une puissance d'un $`e_j`$ ou d'un $`c_k`$. Tuer $`P`$ revient donc à poser $`e_j=c_k=1`$. Il reste le groupe $`\langle a_i,b_i\mid\prod[a_i,b_i]=1\rangle`$, dont l'abélianisé est $`\mathbb Z^{2g}`$. ∎

> **Corollaire D3.** Dans le théorème D1, on peut remplacer $`H(\Gamma)\otimes\mathbb Q`$ par $`H(\Gamma)`$. Le test de la note C décide donc exactement l'égalité dans $`H`$ : il ne perd rien.

**Contrôle.** `notorsion.py` calcule la dimension de $`\mathrm{Hom}(H,\mathbb F_\ell)`$ pour $`\ell=2,3,5,7`$ et $`32749`$, pour 19 groupes $`\Gamma_t`$. On trouve toujours $`2g`$, le genre étant calculé à part par la formule de Riemann–Hurwitz. Une torsion d'ordre 2, 3, 5 ou 7 aurait donné une dimension plus grande.

## 3. Réponse aux quatre questions

1. **Combien de couples non bloqués ont une différence de torsion non nulle ?** Aucun, et ce n'est pas un hasard : c'est le théorème D2.
2. **Corrélation avec les facteurs de $`p`$ ?** Sans objet, puisque la torsion est nulle.
3. **Un invariant fini plus fin existe-t-il ?** Pas dans la torsion de $`H`$. Mais oui par une autre voie : voir la [note E](FINER.fr.md).
4. **Un troisième coup ?** La torsion n'en donne pas. Nous n'en annonçons aucun.

**Une piste voisine, essayée et négative.** On peut tuer moins : seulement les différences $`\psi(x)-x`$ pour $`x\in P`$, ce qui suffit au théorème 5. Le quotient a alors de la torsion d'ordre 2 et 3 venant des points elliptiques. Nous avons calculé la partie d'ordre 2 pour 6 552 orientations de 5 553 couples : elle est toujours nulle. C'est un calcul partiel, pas une preuve.

## 4. Lien avec ce qui est connu

Les fonctions $`s`$ du critère, antisymétriques sous $`S`$ et liées par des relations à trois termes, ressemblent fortement aux **symboles modulaires de Manin** (1972), qui décrivent l'homologie des courbes modulaires par les classes $`\Gamma\backslash\mathrm{PSL}_2(\mathbb Z)`$. Le théorème D1 en est probablement une forme duale, donc sans doute connu des spécialistes. Ce rapprochement est fait de mémoire et doit être vérifié. Ce qui est propre à notre travail est son **usage** : une obstruction aux coups qui conservent le polynôme de Jones.
