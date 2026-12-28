# Famille dorée : pourquoi $J_a=u^{-1}\Sigma_{a-1}$ quand $a^2+a\equiv1 \pmod s$

> **Archive, 28 décembre 2026. Remplacé en partie par la suite.** La « colle » finale (de l'identité vectorielle à $J_a=u^{-1}\Sigma_{a-1}$ pour des mots quelconques) et la réciproque sont maintenant **vérifiées par Lean** dans [`lean/Golden.lean`](../../../lean/Golden.lean) (`golden_T`, `golden_any`, `golden_converse`). La réciproque prouvée est pour une unité $\pm u^k$, pas pour une unité quelconque (voir l'audit, §4). Les mentions contraires ci-dessous datent d'avant. Les chemins `/home/claude/…` et les renvois à `cases/REPORT.md` désignent l'environnement de travail, non archivé. Note publiée : [`golden/`](../../../golden/README.fr.md).

*Agent « note50_doree », 28 déc. 2026. Statuts : **PROUVÉ** (preuve écrite ici ; « Lean » signifie que le cœur est vérifié par Lean 4.37 + Mathlib), **CALCULÉ** (arithmétique exacte, pas une preuve), **CONJECTURÉ**. Les conventions sont celles de `cases/REPORT.md` (§0) : modèle 1, $\rho(S)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, $\rho(T)=\begin{pmatrix}u&1\\0&u^{-1}\end{pmatrix}$, $\gamma_a=\begin{pmatrix}a&b\\ s&a^*\end{pmatrix}$, $\Sigma_a=C(\gamma_a)$, $J_a=C-\delta D$, $\delta=u-u^{-1}$, $\bar g=\varepsilon g\varepsilon$ avec $\varepsilon=\mathrm{diag}(1,-1)$, et $'$ : $u\mapsto u^{-1}$.*

## Verdict

**La conjecture est un théorème, avec l'unité exacte :**
$$a^2+a\equiv1 \pmod s\ \Longrightarrow\ J_a=u^{-1}\,\Sigma_{a-1}\quad\text{exactement (ni signe, ni miroir).}$$
Elle découle d'une **identité vectorielle**, plus forte :
$$\rho(\gamma_a)\,w_-=e_1+u^{-1}\rho(\gamma_{a-1})\,e_1,\qquad w_-=(1,-\delta)^T .$$
La ligne du bas donne $J_a=u^{-1}\Sigma_{a-1}$. La ligne du haut donne en prime $A(\gamma_a)-\delta B(\gamma_a)=1+u^{-1}A(\gamma_{a-1})$.

**Le pourquoi géométrique.** $a^*=a+1$ veut dire que $N=\gamma_a\varepsilon$, qui est de déterminant $-1$, a pour polynôme caractéristique $x^2+x-1$ : c'est une **réflexion glissée dorée** (valeurs propres $1/\varphi$ et $-\varphi$). Par le nombre de classes 1 de $\mathbb Z[\varphi]$, toutes ces matrices sont des conjuguées tordues $\gamma=gU\bar g^{-1}$ de $U=ST$. La représentation quantique, elle, est **unitaire** pour une forme hermitienne (la forme de Squier du Burau). Ces deux faits ensemble transportent la relation classique $N+N^2=1$ en une relation quantique $K+Q=I$, et cette relation est exactement l'identité ci-dessus.

## 1. Reproduction (tâche 1) — CALCULÉ

- **Code.** `lib.py` est indépendant de `ql.py` : Laurent exact, décomposition d'Euclide propre, modèle 1.
- **Contrôles du code.**
  - $\Sigma_a$ coïncide à unité près avec `conj12.RS` pour toutes les fractions $s<80$ (D1).
  - Le Jones de $3_1$, $4_1$, $5_1$, $5_2$, $6_1$ est retrouvé (valeurs absolues, $t=-u^2$) (`t1.py`).
- **Famille dorée, $s<1500$** (`t2.py`) : **389/389**, avec l'unité **toujours exactement $(+1,\,u^{-1})$**. Seul $s=5$ vérifie aussi la version miroir, car $J_2=[5]$ y est symétrique.
- **Identité vectorielle** (`t4.py`) : 389/389.
- **Grands $s$** (`t22.py`) : 40 valeurs aléatoires de $s=t^2+tr-r^2$ jusqu'à $4\cdot10^6$, toutes vérifiées.
- **Conjuguées tordues aléatoires** (`t21.py`) : 300 matrices $gU\bar g^{-1}$ non normalisées (entrées négatives) vérifient l'identité vectorielle.
- **Unité commune à tous les JS** : les 777 paires JS du census $s<3000$ (et pas seulement les dorées) se réalisent toutes sous la forme $J_x=u^{-1}\Sigma_y$ exacte, pour des représentants convenables. C'est CALCULÉ, et c'est forcé par T2 et le support de $J$ ($N_y=N_x+1$).

## 2. Le théorème (tâche 2) — PROUVÉ

**Lemme A (conjugaison tordue ; PROUVÉ, Lean `Twisted.lean`, `golden_is_twisted`).**

*Énoncé.* Si $a(a+1)-bc=1$, il existe $g=\begin{pmatrix}p&q\\r&t\end{pmatrix}\in SL_2(\mathbb Z)$ tel que
$$\begin{pmatrix}a&b\\c&a+1\end{pmatrix}=gU\bar g^{-1}=\begin{pmatrix}qt+qr-pr & q^2+qp-p^2\\ t^2+tr-r^2 & tq+tp-rp\end{pmatrix}.$$

*Preuve.* C'est une descente d'Euclide.
- Deux mouvements préservent la famille : la conjugaison tordue par $T^k$, qui envoie $(a,b,c)$ sur $(a+kc,\ b+k(2a+1)+k^2c,\ c)$, et celle par $S$, qui envoie $(a,b,c)$ sur $(-(a+1),\,c,\,b)$.
- Si $|c|\ge2$, on choisit $k$ tel que $|2a+1|\le|c|$. Comme $4bc=(2a+1)^2-5$, on obtient $|b|<|c|$, puis on échange $b$ et $c$ par $S$.
- Le cas $c=0$ est impossible. Les cas $|c|=1$ sont explicites.

On peut aussi conclure par Latimer–MacDuffee : $h(\mathbb Z[\varphi])=1$, et l'unité $F=U\varepsilon$ est de norme $-1$. ∎

*Corollaire (PROUVÉ).* Les $s$ qui portent une racine dorée sont exactement les $s$ **représentés primitivement par la forme normique $t^2+tr-r^2$** de $\mathbb Z[\varphi]$. Classiquement, ce sont les $s$ dont tous les facteurs premiers sont $\equiv\pm1 \pmod 5$, avec éventuellement un seul facteur 5. Dans ce cas, $s=N(t+r\varphi)$ et $a=qt+qr-pr$.

**Lemme B (barre ; PROUVÉ, Lean `bar_T`, `bar_S`).** $\rho(\bar g)=E\,\rho(g)'\,E$ avec $E=\mathrm{diag}(1,-1)$.

*Preuve.* On le vérifie sur $T$ et $S$ (Lean), puis on conclut par multiplicativité. C'est le D6 du rapport « cases ». ∎

**Lemme C (unitarité ; PROUVÉ, Lean `unit_T`, `unit_S`).** Avec $H=\begin{pmatrix}\delta&1\\-1&\delta\end{pmatrix}$, on a $\rho(g)'^{\,T}H\rho(g)=H$ pour tout $g$.

*Preuve.* On le vérifie sur les générateurs (Lean), puis on conclut par multiplicativité. Par sympy, $H$ est l'unique forme de ce type à scalaire près. C'est la forme de Squier ([Squier 1984](https://www.ams.org/proc/1984-090-02/S0002-9939-1984-0727232-8/), *The Burau representation is unitary*), restreinte à l'image de $B_3\to SL_2(\mathbb Z)$. ∎

**Lemme D (relation dorée quantique ; PROUVÉ, Lean `golden_relation`).** Posons $P=\rho(U)$ et $J_0=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$. Alors
$$\underbrace{P\,E\begin{pmatrix}\delta&1\\-1&\delta\end{pmatrix}J_0^{-1}}_{K}\;+\;\underbrace{P\,E\,P'\,E}_{Q=\rho(U\bar U)}\;=\;I .$$
Explicitement, $K=\begin{pmatrix}\delta/u&1/u\\1/u&-u^2\end{pmatrix}$ et $Q=\begin{pmatrix}u^{-2}&-u^{-1}\\-u^{-1}&u^2+1\end{pmatrix}$. En $u=1$, on retrouve $F+F^2=I$ pour $F=U\varepsilon$ ($x^2+x-1=0$). ∎

**Théorème (PROUVÉ ; cœur algébrique en Lean, `golden_vector`).** Pour tout $\gamma=gU\bar g^{-1}$,
$$\rho(\gamma)\,w_-=e_1-\rho(\gamma\bar\gamma)\,e_1 .$$

*Preuve.* Posons $G=\rho(g)$.
1. Par le lemme B, $\rho(\gamma)=G\,P\,E\,(G')^{-1}E$.
2. Par le lemme C, $(G')^{-1}=H^{-T}G^TH^T$. Comme $\det G=1$, on a aussi $G^T=J_0^{-1}G^{-1}J_0$.
3. Le calcul direct donne $J_0H^TEw_-=N_6\,e_1$ (**corrigé** le 28 décembre ; la version d'origine portait $\frac{N_6}{\delta}$, une coquille relevée par l'audit et vérifiée avec sympy), avec $H$ normalisé comme ci-dessus. Il en résulte $\rho(\gamma)w_-=G\,K\,G^{-1}e_1$.
4. Toujours par le lemme B, $\rho(\gamma\bar\gamma)=G\,Q\,G^{-1}$.
5. Le lemme D conclut. ∎

Dans Lean, l'énoncé est formulé pour $G$ quelconque de déterminant 1 et pour une matrice $G_2$ quelconque vérifiant $G_2^THG=H$ (elle joue le rôle de $G'$). Il est prouvé par `linear_combination`, avec des coefficients calculés par `lean_coef2.py`.

**Côté classique (PROUVÉ, Lean `classical_gg`, `det_prev`).** Si $a(a+1)-bs=1$, alors $\gamma_a\bar\gamma_a=-\gamma_{a-1}T^{-1}$, où $\gamma_{a-1}=\begin{pmatrix}a-1&a-1-b\\ s&s-a-2\end{pmatrix}$. On a bien $(a-1)^{-1}\equiv-(a+2)$.

**Corollaire (PROUVÉ).** On a $\rho(\gamma\bar\gamma)e_1=-\rho(\gamma_{a-1})\rho(T)^{-1}e_1=-u^{-1}\rho(\gamma_{a-1})e_1$. D'où $\rho(\gamma_a)w_-=e_1+u^{-1}\rho(\gamma_{a-1})e_1$. Comme $e_2^Te_1=0$, on obtient $J_a=u^{-1}\Sigma_{a-1}$. On retrouve aussi $J_a=J_{a+1}$ et $\Sigma_{a-1}=\Sigma_{a+2}$ (D6).

**Ce qui n'est pas dans Lean.** La partie « colle » n'est vérifiée qu'à la main :
- $\rho$ est un homomorphisme bien défini $SL_2(\mathbb Z)\to SL_2(\mathbb Z[u^{\pm}])$ ;
- multiplicativité de la barre et de l'unitarité ;
- dictionnaire $J=e_2^T\rho\,w_-$, $\Sigma=e_2^T\rho\,e_1$ (D2 du rapport « cases ») ;
- $\det\rho(g)'=1$, qui sert à remplacer l'inverse par l'adjugée.

Tout cela est standard. Lean vérifie les quatre lemmes de générateurs, la relation $K+Q=I$, l'identité vectorielle générique, l'identité classique et le lemme A (`#print axioms` : seulement propext, choice, Quot.sound ; aucun `sorry`).

**Réciproque partielle (PROUVÉ, avec un contrôle CALCULÉ).**
- *Énoncé.* $J_a\sim\Sigma_{a-1}$ (unité quelconque) $\Rightarrow a^2+a\equiv1$.
- *Preuve.* Le lemme de pente T1 (PROUVÉ dans « cases ») donne $-(a+a^{-1})\equiv(a-1)^{-1}-(a-1)$. Multiplier par $a(a-1)$ donne $a^2+a-1\equiv0$. ∎
- *Contrôle.* $s<700$, toutes les valeurs de $a$, miroir compris (`t14.py`) : 183 cas, tous dorés, et 0 cas non doré.

**Identité universelle (PROUVÉ, calcul direct).** On a $w_-=\rho(U^{-1})e_1-\rho(\bar U)e_1$, donc, **pour tout $\gamma$** :
$$J(\gamma)=\Sigma(\gamma U^{-1})-\Sigma(\gamma\bar U).$$
Jones est ainsi une différence de deux dénominateurs. C'est le même esprit que $J=qR+(1-q)S$ et que la formule de Wakui (voir §4).

**Lecture géométrique.**
- $N=\gamma_a\varepsilon$ agit sur $\mathbb H$ comme une réflexion glissée. Son axe a pour extrémités $x_\pm=\frac{(2a+1)\pm\sqrt5}{2s}$, deux irrationnels $GL_2(\mathbb Z)$-équivalents à $\varphi$.
- Son carré $\gamma\bar\gamma$ est hyperbolique, conjugué à $\begin{pmatrix}1&-1\\-1&2\end{pmatrix}$, de trace $3=\varphi^2+\varphi^{-2}$. La géodésique fermée correspondante est celle de $\varphi$ sur la surface modulaire.
- Sur les fractions continues (CALCULÉ, `t13.py`), on observe $s/a=[w,k,1,k+1,w^R]$ et $s/(a-1)=[w,k,k+3,w^R]$, donc $(1,m)\to(m+2)$ au centre. C'est la règle locale observée dans « cases », ici expliquée dans le seul cas doré.
- Le « nombre doré » intervient donc au sens propre. La famille, c'est l'orbite tordue de $U$, et l'identité, c'est la $q$-déformation de la relation $N^2+N=1$ (celle de $1/\varphi$), transportée par l'unitarité.

## 3. Réciproque et les 382 paires non dorées (tâche 3) — CALCULÉ / CONJECTURÉ

- **La réciproque large est fausse** (CALCULÉ). 382 des 777 paires JS ($s<3000$) ne sont pas dorées.
  - Aucune n'est dans une classe (union des arêtes SS, JJ, JS) qui contient une paire dorée.
  - 141 sont à des $s$ sans racine dorée ($s=49$, 65, 85…). Elles relèvent donc d'un autre mécanisme (`t15.py`).
- **Aucune relation affine ou de Möbius simple** entre les représentants $(a,b)$ n'est universelle. La plus fréquente, $b=a\pm3$, ne couvre que 45 paires, et la famille candidate « $3(a^*-a)-s=\pm7$ » ne marche que dans 58 cas sur 312 (`t7.py`–`t9.py`). Ce résultat négatif est gardé.
- **Familles à un paramètre** (`t16.py`). 130 des 382 paires se prolongent en au moins deux pas d'une famille où certaines entrées de la fraction continue avancent de $+1$, pour 18 motifs distincts. Trois familles sont testées sur de longues plages (`t17.py`, toutes vraies) :
  - **F1** : $[n,1,n,n]\leftrightarrow[n+2,n-1,n+1]$, avec $s=n(n+1)^2+1$ ; 28/28 pour $n\le29$ (exemples : 49, 101, 181…) ;
  - **F2** : $[n,n-2,1,n-2]\leftrightarrow[n-1,n+1,n-2]$ ; 27/27 ($n=3$ est doré, $s=11$) ;
  - **F3** : $[p,k,1,k+p-1,1,p-1]\leftrightarrow[p,k+p+1,k,1,p-1]$ ; 110/110 pour $p,k\le11$, avec $b\equiv a+p$.
- **Le défaut $\lambda$** (`t19.py`, `t20.py`). Écrivons $\rho(\gamma_x)w_--u^{-1}\rho(\gamma_y)e_1=\lambda\,e_1$, ce qui est toujours possible quand $J_x=u^{-1}\Sigma_y$.
  - Pour les paires dorées, $\lambda=1$ : c'est le Jones du nœud trivial.
  - Pour **229/382** paires non dorées, $\lambda$ normalisé est **le polynôme de Jones d'un nœud ou entrelacs rationnel plus petit**, de déterminant $\lambda(1)$. Les plus fréquents sont le trèfle (43 fois) et $T(2,5)$ (14 fois). La recherche est limitée à $\lambda(1)<300$, donc 153 restent non testées ou négatives.
- **CONJECTURÉ (piste).** Les JS non dorées viendraient d'une identité généralisée $\rho(\gamma_x)w_-=J_h\,e_1+u^{-1}\rho(\gamma_y)e_1$. Elle serait obtenue en remplaçant $U$ par d'autres représentants de classes tordues (traces $a-a^*$ autres que $-1$), pour lesquels $K_W$ ne serait plus $I-Q_W$ mais « $J_h\cdot I-Q_W$ modulo $\ker e_2^T$ ». Je n'ai pas de preuve.

## 4. Littérature (tâche 4) — recherche web seulement

- **[Kogiso et al., arXiv:2403.08446](https://arxiv.org/html/2403.08446v2).**
  - (4.3) : $J_\alpha=q\mathcal R_\alpha+(1-q)\mathcal S_\alpha$, d'après Morier-Genoud–Ovsienko, Prop. A.1.
  - (4.4) : théorème de Wakui, $(a,p)_q=J_{p/a}(q)+q(a-r,r)_q$, avec $\mathcal S_{p/a}=(a-r,r)_q$.
  - Je n'y ai trouvé **aucune égalité entre $J$ et le $\mathcal S$ d'un autre rationnel**, et aucune mention de $\varphi$ ou de $x^2+x-1$. La page n'a été lue que jusqu'à 100 000 caractères sur 101 690, mais le reste est la bibliographie.
- **[Ren–Yanagawa, arXiv:2502.02974](https://arxiv.org/pdf/2502.02974v2).** On y trouve des $q$-transposées, $J=qR^\sharp+(1-q)S^\sharp=R^{\flat\vee}$, et la palindromie de $S^\flat_{r/s}$ ssi $r^2\equiv-1$. Rien sur le nombre d'or.
- **[Leclere–Morier-Genoud, arXiv:2101.02953](https://ar5iv.labs.arxiv.org/html/2101.02953).** Ce sont les $q$-irrationnels quadratiques : $[x]_q$ vérifie une équation quadratique à coefficients dans $\mathbb Z[q]$, avec l'exemple $1+\sqrt2$. Dans la partie lue (100 000 caractères sur 130 495), il n'y a ni conjugaison tordue ni forme hermitienne. C'est le cadre naturel pour $[\varphi]_q$, mais le lien avec Jones n'y est pas.
- **[Lawrence–Rosenstein, *Jones rational coincidences*, arXiv:2105.13897](https://ar5iv.arxiv.org/html/2105.13897).** Il s'agit des coïncidences JJ (moves « Templates »), pas de JS. Lu en partie seulement.
- **[Diao–Hetyei, arXiv:2603.21049](https://arxiv.org/pdf/2603.21049).** Formules de Jones de rationnels ; pas de $J=\mathcal S$ d'un autre rationnel.
- **[Squier 1984](https://www.ams.org/proc/1984-090-02/S0002-9939-1984-0727232-8/).** C'est la source classique de l'unitarité (lemme C).
- **Bilan.** Je n'ai trouvé nulle part l'égalité $J_a=u^{-1}\Sigma_{a-1}$, ni le type JS. Les ingrédients (unitarité de Squier, classes tordues, $h(\mathbb Q(\sqrt5))=1$) sont classiques. **Nouveauté possible, mais non garantie** : la recherche est limitée.

## Fichiers (`/home/claude/note50_doree/`)

- **Bibliothèque et tests.**
  - `lib.py` : bibliothèque exacte indépendante.
  - `t1.py` : contrôles du code (D1 et nœuds connus).
  - `t2.py` : conjecture et unité.
  - `t4.py`, `t21.py`, `t22.py` : identité vectorielle.
  - `t3.py` : recherche de $g$.
  - `t14.py` : réciproque.
- **Symbolique.** `herm.py` (forme hermitienne), `sym1.py` et `sym2.py` (preuve symbolique générique), `lean_coef*.py` (coefficients pour Lean).
- **Lean.**
  - `lean/Doree.lean` : `unit_T`, `unit_S`, `bar_T`, `bar_S`, `golden_relation`, `golden_vector`, `classical_gg`, `det_prev`.
  - `lean/Twisted.lean` : lemme A, `golden_is_twisted`.
  - Compilation : `source /tmp/leanmod3/env.sh && lean lean/Doree.lean && lean lean/Twisted.lean` (environ 15 s chacun, aucune erreur).
- **Non dorées.** `t5.py`–`t20.py`, avec `js.txt`, `reps.pkl`, `rest.pkl`, `fam.pkl`.
