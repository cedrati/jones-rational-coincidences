# Famille F3 : $J(\gamma_a)=u^{-1}\Sigma(\gamma_{a+p})$ — théorème, avec une preuve Lean

> **Archive, 28 décembre 2026.** Le fichier Lean est dans [`lean/F3.lean`](../../lean/F3.lean) du dépôt, son journal dans [`lean/compilation_F3.log`](../../lean/compilation_F3.log). Les chemins `/home/claude/…`, `deps/` et `build/` désignent l'environnement de travail. Note publiée : [`golden/`, §6](../../golden/README.fr.md).

*Agent « note55_F3 », 28 déc. 2026.*

**Statuts.**
- **LEAN** : compilé, Lean 4.37.0 + Mathlib, sans `sorry` ni `native_decide` ; `#print axioms` donne seulement `propext`, `Classical.choice`, `Quot.sound`.
- **PROUVÉ** : preuve écrite ici.
- **CALCULÉ** : arithmétique exacte, ce n'est pas une preuve.
- **CONJECTURÉ** : non démontré.

**Conventions.** Ce sont celles de la note 50 :
- $\rho(S)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, $\rho(T)=\begin{pmatrix}u&1\\0&u^{-1}\end{pmatrix}$, $\delta=u-u^{-1}$, $N_6=u^2-1+u^{-2}$, $[n]=(u^n-u^{-n})/\delta$ ;
- $J(\gamma)=\mathrm{tr}\,\rho(\gamma T)-u\,\mathrm{tr}\,\rho(\gamma)=C-\delta D$ et $\Sigma(\gamma)=C$ ;
- $\gamma_x=(x,\ast;s,x^\ast)$ avec $0<x,x^\ast<s$ ;
- $w_-=(1,-\delta)^T$.

## Verdict

**F3 est un théorème (LEAN).** Posons $m=k+1$ et $n=k+p+1$ (donc $n-m=p$). Alors
$$s=p^2mn-1,\qquad a=n(pm-1),\qquad b=m(pn-1)=a+p .$$
Pour tous $p\ge2$ et $k\ge1$, et pour tous mots qui représentent $\gamma_a$ et $\gamma_b$ :
$$J(\gamma_a)=u^{-1}\,\Sigma(\gamma_b)\qquad\text{exactement : signe }+,\ \text{unité }u^{-1},\ \text{pas de miroir.}$$
On a $s/a=[p,k,1,k+p-1,1,p-1]$ (côté nœud) et $s/b=[p,k+p+1,k,1,p-1]$ (côté fraction).

**Identité vectorielle (plus forte).** Elle vaut pour **tous** $p,k\in\mathbb Z$, avec les mots explicites :
$$\rho(\gamma_a)\,w_-=\lambda_p\,e_1+u^{-1}\rho(\gamma_b)\,e_1,\qquad \lambda_p=-\bigl(u^p+u^{-2}[p-1]\bigr)=u^{-1}J\!\begin{pmatrix}1&0\\-p&1\end{pmatrix}.$$
Le défaut $\lambda_p$ est donc, à l'unité $-u^{-1}$ et au miroir près, le Jones de l'entrelacs torique $T(2,p)$.

**F1 et F2 sont aussi des théorèmes (LEAN).** La preuve est la même, avec la même unité $u^{-1}$. Le défaut y est aussi torique : $T(2,n+1)$ pour F1, $T(2,n-1)$ pour F2.

**Le mécanisme conceptuel n'est pas trouvé.** La preuve est une identité de fractions rationnelles en trois variables indépendantes $u$, $X=u^p$, $Y=u^k$. Elle est vérifiée par sympy et par Lean (`field_simp; ring`). Ce n'est pas un analogue de « $K+Q=I$ ». Les pistes structurelles testées échouent (§4, résultats négatifs gardés).

## 1. Reproduction et formes closes — CALCULÉ, puis LEAN

- **Plage $p\in[2,30]$, $k\in[1,30]$** (`f3a.py 30`) : 870/870. L'unité est toujours exactement $(+1,u^{-1})$ (`unit` = `(1,-1)`). La variante miroir $J\sim\Sigma'$ n'est jamais vraie. On a toujours $b-a=p$.
- **Formes closes.**
  - Matrices entières (sympy `sym2.py` ; **LEAN** `m_wJ`, `m_wK`, pour tous $p,k\in\mathbb Z$) :
    $$\gamma_a=\begin{pmatrix}a& k^2p-k^2+kp^2+kp-3k+p^2-p-1\\ s& k^2p^2-k^2p+kp^3+kp^2-2kp-k+p^3-p-2\end{pmatrix},\quad \gamma_b=\begin{pmatrix}b& k^2+kp+2k+p+2\\ s& k^2p+kp^2+2kp+k+p^2+2p+1\end{pmatrix}.$$
    En particulier $b^\ast-b=2k+p+2$.
  - Ce sont les $\gamma$ normalisés de `lib.gam` pour $p,k\le14$ (CALCULÉ). Pour tout $p\ge2$, $k\ge1$, les coins sont dans $]0,s[$ (**LEAN**, par `nlinarith`, dans `F3_main`).
- **Arithmétique.** $p^2mn\equiv1$, donc $a\equiv p^{-1}-n$ et $b\equiv p^{-1}-m \pmod s$.
- **Sous-famille dorée.** Elle correspond exactement à $p=2$. La trace tordue vaut $a^\ast-a=k^2p^2-2k^2p+kp^3-4kp+p^3-p^2-p-1$ : elle est égale à $1$ pour $p=2$, et elle est $>1$ pour $p\ge3$ (ex. $p=3$ : $3k^2+15k+14$).
  - Pour $p=2$ : $s=4(k+1)(k+3)-1=(2k+4)^2-5$, c'est-à-dire $s=t^2-5$ avec $t$ pair $\ge6$.
  - Sur $p,k\le30$ : 30 cas dorés, tous à $p=2$.
- **Lien avec les fractions continues.** Les continuants donnent $s/a=[p;k,1,k+p-1,1,p-1]$ et $s/b=[p;k+p+1,k,1,p-1]$.
  - C'est vérifié symboliquement (sympy, identité polynomiale en $p,k$) et sur tous les cas numériques.
  - Ce lien n'est pas en Lean. Le théorème Lean est énoncé sur les matrices, ce qui suffit.

## 2. Le théorème et sa preuve

**Lemme 1 (mots ; PROUVÉ, matrices en LEAN).**
- Pour une fraction continue de longueur paire $[c_0,\dots,c_5]$, on prend $M=\prod\begin{pmatrix}c_i&1\\1&0\end{pmatrix}$, $R=\begin{pmatrix}0&1\\1&0\end{pmatrix}=S\varepsilon$ et $\varepsilon=\mathrm{diag}(1,-1)$.
- On a $\gamma_a=RM\varepsilon T=S\bar M T$, d'où le mot
$$w_J=S\,T^{-p}S^{-1}\,T^{k}\,S\,T^{-1}S^{-1}\,T^{k+p-1}\,S\,T^{-1}S^{-1}\,T^{p-1}\,S\,T .$$
- Pour une longueur impaire, on a $\gamma_b=R\prod(\cdots)$, et $RT^cR=ST^{-c}S^{-1}$ donne
$$w_K=S\,T^{-p}S^{-1}\,T^{k+p+1}\,S\,T^{-k}S^{-1}\,T\,S\,T^{-(p-1)}S^{-1}.$$
- En Lean, `m_wJ` et `m_wK` calculent les matrices entières de ces mots pour tous $p,k\in\mathbb Z$.

**Lemme 2 (LEAN `rep_Tz`).** Sur tout corps où $\delta\ne0$ et pour tout $n\in\mathbb Z$ :
$$\rho(T^n)=\begin{pmatrix}u^n&[n]\\0&u^{-n}\end{pmatrix}.$$

**Théorème A (identité vectorielle ; LEAN `F3_vec`, pour tous $p,k\in\mathbb Z$).**
$$\rho(w_J)\,w_-=\lambda_p\,e_1+u^{-1}\rho(w_K)\,e_1,\qquad \lambda_p=-\bigl(u^p+u^{-2}[p-1]\bigr).$$

*Preuve.* Par le lemme 2, chaque facteur $\rho(T^{c})$, où $c$ est l'une des formes affines $\pm p$, $k$, $k+p\pm1$, $p-1$, $-k$, $\pm1$, a des entrées rationnelles en $u$, $X=u^p$, $Y=u^k$, avec $\delta$ au dénominateur.
- Les deux membres sont donc des vecteurs de $\mathbb Q(u,X,Y)$.
- Leur égalité est une identité de fractions rationnelles, **avec $X$ et $Y$ indéterminées indépendantes**. sympy (`sym1.py`, `sym3.py`) et Lean (`generalize (u:K)^p = X`, puis `field_simp; ring`, pour tout corps) la vérifient.
- On spécialise ensuite $X=u^p$, $Y=u^k$, ce qui est licite parce que les dénominateurs sont des monômes et des puissances de $\delta\neq0$. ∎

La preuve se fait vecteur par vecteur, de droite à gauche. Les expressions croissent de façon fibonaccienne et restent minuscules : Lean compile le fichier en 13 s.

**Corollaire B (LEAN `F3_laurent`, dans $\mathbb Z[u^{\pm1}]$, pour tous $p,k\in\mathbb Z$).**
- *Ligne du bas* : $J(w_J)=u^{-1}\Sigma(w_K)$.
- *Ligne du haut* : $\delta\,(A-\delta B-u^{-1}A')=-(u^{p+1}-u^{p-1}+u^{p-3}-u^{-p-1})$.
- *Passage à $\mathbb Z[u^{\pm1}]$* : par l'injectivité dans le corps des fractions, comme dans `Golden.lean`. On utilise $J=C-\delta D$ et $\Sigma=C$.

**Théorème C (F3, forme finale ; LEAN `F3_main`).**
- *Hypothèses* : $p\ge2$, $k\ge1$, $s,a,b$ comme ci-dessus, et $w,w'$ des mots **quelconques** dont les matrices ont pour premières colonnes $(a,s)$ et $(b,s)$, avec des coins inférieurs droits dans $]0,s[$.
- *Conclusion* : $J(w)=u^{-1}\Sigma(w')$.
- *Ingrédients* :
  - le lemme `SLZ_eq_of_col` : la première colonne et le coin normalisé déterminent la matrice ;
  - `J_congr` et `Sig_congr` de la note 54 : $\rho$ ne dépend que de la matrice, via la présentation de $SL_2(\mathbb Z)$.

**Identification du défaut (PROUVÉ, une ligne ; CALCULÉ pour $p\le39$).**
- On a $\rho\begin{pmatrix}1&0\\m&1\end{pmatrix}=\begin{pmatrix}u^m&0\\ [m]&u^{-m}\end{pmatrix}$. Donc $J_m:=J\begin{pmatrix}1&0\\m&1\end{pmatrix}=(u^m-N_6u^{-m})/\delta$, ce qui est le Jones de $T(2,m)$ dans cette normalisation.
- On vérifie que $u^{-1}J_{-p}=-(u^pN_6-u^{-p})/(u\delta)=\lambda_p$, et que $J_{-m}=-J_m'$.
- Contrôle (`cover.py`) : 38/38.

**F1 et F2 (LEAN `F1_vec`, `F2_vec`, `F1_laurent`, `F2_laurent`, `F1_main`, `F2_main`).**

| | Fractions continues | $s$ | $a$ | $b$ | Défaut $\lambda$ |
|---|---|---|---|---|---|
| F1 ($n\ge2$) | $[n,1,n,n]\leftrightarrow[n+2,n-1,n+1]$ | $n^3+2n^2+n+1$ | $n^2+n+1$ | $n^2$ | $(u^nN_6-u^{-n-2})/\delta=-u^{-1}J_{-(n+1)}$ |
| F2 ($n\ge3$) | $[n,n-2,1,n-2]\leftrightarrow[n-1,n+1,n-2]$ | $n^3-2n^2+n-1$ | $n^2-2n$ | $n^2-n-1$ | $(u^{-n}-u^{n-2}N_6)/\delta=u^{-1}J_{-(n-1)}$ |

Dans les deux cas, $J(\gamma_a)=u^{-1}\Sigma(\gamma_b)$ exactement.

**Résumé des quatre familles.** Les familles dorée, F1, F2 et F3 vérifient toutes
$$\rho(\gamma_x)w_-=\lambda\,e_1+u^{-1}\rho(\gamma_y)e_1,$$
avec $\lambda$ égal à une unité près au Jones d'un entrelacs torique $T(2,m)$ :
- doré : $\lambda=1$, le nœud trivial ;
- F3 : $m=p$ ;
- F1 : $m=n+1$ ;
- F2 : $m=n-1$.

Pour $p=2$, F3 et le théorème doré donnent **deux** identités vectorielles différentes pour le même $J_a$ : $\lambda=1$ avec $\gamma_{a-1}$, et $\lambda=-(u^2+u^{-2})$ (Hopf) avec $\gamma_{a+2}$. Elles sont compatibles parce que $\Sigma_{a-1}=\Sigma_{a+2}=uJ_a$.

## 3. Vérification numérique indépendante (tâche 5) — CALCULÉ

`check5.py` part des formes closes $(s,a,b)$, prend $\gamma$ normalisé par Euclide (`lib.gam`, `decomp`, une décomposition différente des mots de la preuve), puis calcule $J$ et $\Sigma$ en Laurent exact.
- **Les 267 instances de F3 avec $s<20000$** : $J=u^{-1}\Sigma$ exact, 267/267. La ligne du haut donne bien $\lambda_p$ (267/267), et les fractions continues redonnent $(s,a)$ et $(s,b)$.
- **63 cas aléatoires ou grands** : $p,k\le400$ aléatoires, plus $(2,3000)$, $(1000,1)$ et $(300,500)$, avec $s$ jusqu'à $s_{\max}=39\,518\,540\,039\approx4\cdot10^{10}$. Résultat : 63/63, sur les trois tests.
- **Total** : 330/330 (`check5.out`).

## 4. Recherche d'un mécanisme général — résultats négatifs gardés

1. **Ce n'est pas une classe tordue fixe** (PROUVÉ, calcul direct). La trace tordue $a-a^\ast$ dépend de $k$ dès que $p\ge3$. Le mécanisme doré, qui est l'orbite tordue de $U$ (trace $-1$), ne couvre que $p=2$.
2. **Pas de relation matricielle de type $K+Q$** (CALCULÉ, `mat1.py`). Avec $Z=\begin{pmatrix}1&-\delta\\-\delta&-1\end{pmatrix}$ (donc $Ze_1=w_-$), la matrice $\rho(\gamma_a)Z-u^{-1}\rho(\gamma_b)$ n'est pas scalaire : seule sa première colonne vaut $(\lambda_p,0)$.
   - L'argument qui étend le cas doré à toute l'orbite $g\gamma\bar g^{-1}$ ne s'applique donc pas tel quel avec $g=1$.
   - Je n'ai pas cherché d'autre décomposition $\gamma_a=gW\bar g^{-1}$.
3. **Pas de relation simple entre $\gamma_a$ et $\gamma_b$** (CALCULÉ, `rel.py`). J'ai testé $\gamma_a^{-1}\gamma_b$, $\gamma_b\gamma_a^{-1}$, $\gamma_a\bar\gamma_a$, $\gamma_a^{-1}\bar\gamma_b$ et d'autres combinaisons : aucune n'est de forme simple (traces de degré 4 à 7 en $p,k$). L'analogue de $\gamma\bar\gamma=-\gamma_{a-1}T^{-1}$ manque.
4. **F3 est rigide** (CALCULÉ, `expl1.py`). Dans le moule $[x,k,1,k+z,1,y]\leftrightarrow[x,k+z+2,k,1,y]$, avec $x\le6$, $z\le6$, $y\le6$ et $k\le5$, seules les solutions $(x,z,y)=(p,p-1,p-1)$ marchent.
5. **Le défaut torique est fréquent** (CALCULÉ, `census2.py`, $s<200$, toutes les paires exactes $J_a=u^{-1}\Sigma_b$) :
   - paires dorées : 51 sur 51 à défaut torique ;
   - paires non dorées : 207 sur 369 à défaut torique, et 162 non toriques (par exemple $s=19$, $a=7$, $b=14$).
   - Le défaut torique couvre donc beaucoup, mais pas tout.
6. **Couverture du census** (CALCULÉ, `cover.py`). Il y a 767 classes JS pour $s<3000$, regroupées par $(s,\text{Jones normalisé})$ ; le comptage diffère un peu des 777 de la note 50. F1, F2 et F3 en couvrent 96 :
   - non dorées : 46 par F3, 12 par F1, 12 par F2 ;
   - dorées : 25 par F3, 1 par F2.

   Environ 302 classes non dorées restent hors de ces trois familles.

**CONJECTURÉ.** Il existerait un mécanisme commun « à défaut torique » de la forme
$$\rho(\gamma_x)w_-=\pm u^{j}J_{T(2,m)}\,e_1+u^{-1}\rho(\gamma_y)e_1 ,$$
dont doré, F1, F2 et F3 seraient des cas particuliers. Je n'ai pas de famille à deux paramètres qui contienne à la fois toute la famille dorée et F3.

## 5. Nouveauté (recherche légère) — recherche web seulement

- **Une seule recherche, plus une lecture.** Une recherche web n'a rien trouvé de nouveau par rapport à la note 50.
- **[arXiv:2607.22308](https://arxiv.org/pdf/2607.22308)** (*Nuancing the uniqueness of q-rationals*). D'après le résumé du lecteur web, l'article relie le Jones aux **numérateurs** du même rationnel (Prop. 4.10). Il n'a ni relation Jones/dénominateur d'une **autre** fraction, ni coïncidence entre fractions différentes.
- **Autres résultats** : [Lawrence–Rosenstein](https://ar5iv.arxiv.org/html/2105.13897), [Kogiso et al.](https://arxiv.org/pdf/2403.08446), [Ren–Yanagawa](https://arxiv.org/pdf/2502.02974). Ils sont déjà discutés dans la note 50.
- **Bilan.** Nouveauté possible, non garantie.

## 6. Lean (`/home/claude/note55_F3/lean/`)

- **Fichier `F3.lean`** (environ 330 lignes, il importe `Golden`). Il contient :
  - les lemmes de calcul : `rep_Tz`, `repSinv_val`, `JSig_of_vec`, `algT`, `dK` ;
  - pour F3 : `F3_vec`, `F3_laurent`, `m_wJ`, `m_wK`, `F3_main` ;
  - pour F1 et F2 : `F1_vec`, `F2_vec`, `F1_laurent`, `F2_laurent`, `m_wJ1`, `m_wK1`, `m_wJ2`, `m_wK2`, `F1_main`, `F2_main` ;
  - le lemme de normalisation `SLZ_eq_of_col` ;
  - l'exemple $p=3$, $k=1$ : $s=89$, $(25,16;89,57)$ et $(28,11;89,35)$.
- **Dépendances.** `deps/*.lean`, `Presentation.lean` et `Golden.lean` sont copiés tels quels de `/home/claude/note54_lean_doree/`.
- **Compilation.** `compile_all.sh` supprime `build/`, puis recompile tout depuis un dossier vide. Le journal est dans `compilation.log`, avec les SHA-256 :
  - les 12 fichiers sortent avec le code 0 et 0 erreur ;
  - les 17 `#print axioms` donnent seulement `[propext, Classical.choice, Quot.sound]` ;
  - le grep ne trouve ni `sorry`, ni `admit`, ni `native_decide`, ni `axiom`.
- **Contrôle de non-vacuité.** Une version de `F3_vec` avec un $\lambda$ volontairement faux ne compile pas.
- **Ce qui n'est pas en Lean.**
  - Le lien avec les fractions continues (continuants) : il est vérifié symboliquement et numériquement.
  - L'interprétation de $J$ comme polynôme de Jones, citée comme dans la note 54 (Lawrence–Rosenstein, Th. 4.2).
  - L'identification $\lambda_p\leftrightarrow T(2,p)$, qui est un calcul d'une ligne.

## Fichiers (`/home/claude/note55_F3/`)

- **Reproduction** : `f3a.py` (reproduction, $p,k\le N$), `rows30.pkl`.
- **Preuves symboliques sympy** : `sym1.py` (identité $J=u^{-1}\Sigma$ en $u,X,Y$), `sym2.py` (matrices entières et formes closes), `sym3.py` (défaut).
- **F1, F2, F3** : `eng.py` et `fam.py` (moteur générique pour F1, F2, F3), `fam12.py` (normalisation de F1, F2).
- **Négatifs** : `rel.py`, `mat1.py`, `expl1.py`.
- **Census** : `census.py`, `census2.py`, `pairs200.pkl`, `cover.py`.
- **Vérification de la tâche 5** : `check5.py`, `check5.out`.
- **Lean** : `lean/F3.lean`, `lean/compile_all.sh`, `lean/compilation.log`, `lean/env.sh`.
