# Note 56 — À la recherche d'un « mécanisme à reste torique »

> **Archive, 28 décembre 2026. Complétée depuis.**
> - Le fichier Lean est dans [`lean/Mech.lean`](../../lean/Mech.lean), son journal dans [`lean/compilation_Mech.log`](../../lean/compilation_Mech.log). Les théorèmes pour des mots quelconques, annoncés ci-dessous comme non formalisés, le sont maintenant : `F4_main` et `F5_main`.
> - **F1 est le cas $x=n-1$ de F4.** Le cas $x=0$ donne le renversé, c'est-à-dire l'image miroir du nœud, et pas F1 lui-même comme l'écrit le §2.
> - **Antériorité.** La matrice $Z$, le prolongement au déterminant $-1$, et la symétrie et la positivité des traces sont dans Jouteur, [arXiv:2503.02122](https://arxiv.org/abs/2503.02122) (prop. 2.3 et 2.12), avec une autre normalisation.
> - Les chemins `/home/claude/…` désignent l'environnement de travail ; les fichiers `.pkl` ne sont pas archivés. Note publiée : [`golden/`, §7](../../golden/README.fr.md).

*Agent « note56_mech », 28 déc. 2026.*

**Statuts.**
- **LEAN** : compilé avec Lean 4.37.0 et Mathlib, sans `sorry` ; `#print axioms` donne seulement `propext`, `Classical.choice`, `Quot.sound`.
- **PROUVÉ** : preuve écrite ici.
- **CALCULÉ** : arithmétique exacte, ce n'est pas une preuve.
- **CONJECTURÉ** : non démontré.

**Conventions.** Ce sont celles des notes 50 et 55 :
- $\rho(S)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$, $\rho(T)=\begin{pmatrix}u&1\\0&u^{-1}\end{pmatrix}$ ;
- $\delta=u-u^{-1}$, $N_6=\delta^2+1=u^2-1+u^{-2}$, $w_-=(1,-\delta)^T$ ;
- $J(\gamma)=e_2^T\rho(\gamma)w_-$ et $\Sigma(\gamma)=e_2^T\rho(\gamma)e_1$ ;
- $\bar g=\varepsilon g\varepsilon$ avec $\varepsilon=\mathrm{diag}(1,-1)$, $E=\mathrm{diag}(1,-1)$, et $'$ désigne $u\mapsto u^{-1}$.

## Verdict

1. **Je n'ai pas trouvé d'énoncé conceptuel unique qui contienne doré, F1, F2 et F3.** C'est un résultat négatif, et il est argumenté au §3 : tout mécanisme du type « Cayley–Hamilton d'une seule réflexion quantique », ou « propagation le long d'une orbite tordue », ne produit que la famille dorée.
2. **Ce que j'ai trouvé à la place est un théorème universel (LEAN) qui simplifie et explique le cas doré.**
   - *Énoncé.* Pour **tout** $\gamma\in SL_2(\mathbb Z)$ :
   $$\tau(\gamma)\,\rho(\gamma)w_-=N_6\,\bigl(\rho(\gamma\bar\gamma)-I\bigr)e_1,\qquad \tau(\gamma)=\mathrm{tr}\bigl(\rho(\gamma)Z\bigr),\quad Z=\begin{pmatrix}1&-\delta\\-\delta&-1\end{pmatrix}.$$
   - *Ligne du bas.* $P(\gamma)\,J(\gamma)=\Sigma(\gamma\bar\gamma)$, avec $P=\tau/N_6\in\mathbb Z[u^{\pm1}]$ (PROUVÉ). $P$ est palindromique et vérifie $P(1)=a-d$.
   - *Cas doré.* La famille dorée est exactement le cas $P=-1$.
3. **Deux nouvelles familles prouvées (LEAN), dont une à deux paramètres qui contient F1** :
   - **F4** : $[n,1,x,n-1-x,1,n]\leftrightarrow[n+1,n-1-x,1,x,n+1]$ ;
   - **F5** : $[q,q+1,1,q,q-1,q+2]\leftrightarrow[q,q+3,q-1,q,q+2]$.

   Leur défaut est encore torique : $T(2,n+1)$ pour F4, $T(2,q+1)$ pour F5.
4. **Census $s<3000$ (767 classes JS).** Il reste 302 classes non dorées hors F1–F3.
   - 22 sont nouvellement couvertes par F4 et F5 (19 par F4, 3 par F5).
   - 31 ont un défaut torique mais ne sont pas expliquées.
   - **249 n'ont pas de défaut torique.**
   - **Nouvelle régularité (CALCULÉ, 2062/2062).** Pour tout défaut torique avec $|m|\ge2$, on a $s\equiv\pm1 \pmod m$, où $m=a-b$.

## 1. Le théorème universel « Cayley–Hamilton tordu »

**Lemme 1 (PROUVÉ, et LEAN sous forme générique `univ_vec`).**
- *Énoncé.* Pour tout $g$, on a $Z\rho(g)Z=N_6\,E\rho(g)'E$. Comme $Z^2=N_6 I$, cela revient à $Z\rho(g)Z^{-1}=\rho(\bar g)$.
- *Preuve.* Avec $H$ la forme de Squier, l'unitarité (note 50, lemme C) donne $\rho(g)'^{T}=H\rho(g)^{-1}H^{-1}$. On a ensuite $N_6\,\rho(g)'^T=H\,\mathrm{adj}\rho(g)\,\mathrm{adj}H$, et l'identité $ZXZ=E\,(H\,\mathrm{adj}X\,\mathrm{adj}H)^TE$ vaut pour **toute** matrice $X$ (sympy, `sym1.py`). ∎

**Conséquence.** $\rho$ se prolonge en une représentation projective de $GL_2(\mathbb Z)$ en posant $\hat\rho(\varepsilon)=Z$ : $Z$ est le « $\varepsilon$ quantique ». On a $Ze_1=w_-$, donc
$$J(\gamma)=e_2^T\rho(\gamma)Ze_1=\hat\Sigma(\gamma\varepsilon).$$
- **Jones est le dénominateur quantique de l'élément d'orientation inverse $\gamma\varepsilon$.**
- Une coïncidence JS est donc une égalité de dénominateurs quantiques entre un élément de déterminant $-1$ et un élément de déterminant $+1$ qui ont le même coin classique $s$.
- Dans la base propre de $\rho(T)$ (vecteurs $e_1$ pour la valeur propre $u$, $w_-$ pour $u^{-1}$), $Z$ échange les deux droites propres.

**Théorème U (PROUVÉ ; LEAN `univ_vec_word`, `univ_laurent`, `univ_laurent_top`).** Posons $K=\rho(\gamma)Z$.
- Par le lemme 1 et le lemme B de la note 50, $K^2=N_6\,\rho(\gamma\bar\gamma)$, et $\det K=-N_6$.
- Cayley–Hamilton donne alors $\tau K=K^2+N_6$. On l'applique à $e_1$.
- *Énoncé Lean.* Pour tout mot $w$ : `tau w * J w = ((U - V)^2 + 1) * Sig (w * barW w)`, et la ligne du haut correspondante.

**Divisibilité (PROUVÉ, sur papier).**
- On a $\mathrm{tr}K^2=\tau^2+2N_6=N_6\,\mathrm{tr}\rho(\gamma\bar\gamma)$, donc $\tau^2=N_6(\mathrm{tr}\rho(\gamma\bar\gamma)-2)$.
- Or $u^2N_6=\Phi_{12}(u)$ est irréductible, donc premier dans $\mathbb Z[u]$. Il divise $\tau^2$, donc il divise $\tau$, et $P=\tau/N_6\in\mathbb Z[u^{\pm1}]$.
- *Palindromie.* $\tau'=\mathrm{tr}(\rho(\bar\gamma)Z)=\mathrm{tr}(Z\rho(\gamma))=\tau$, donc $P$ est palindromique.
- *Invariance.* $P$ est invariant par conjugaison tordue $\gamma\mapsto g\gamma\bar g^{-1}$.
- Contrôle (`u5.py`) : 148/148, avec $s$ jusqu'à 3000.

**Ce que vaut $P$ (CALCULÉ, `u3.py`).**
- Pour les petites traces tordues $t=a-d$, on trouve souvent $P=[t]$. Pour $t$ pair, il y a parfois une seconde classe, par exemple $P=[2]^2$ pour $t=4$, $[2][3]$ pour $t=6$, $[2][4]$ pour $t=8$.
- En général, $P$ est un polynôme palindromique à coefficients positifs. Ce n'est ni un dénominateur quantique $\Sigma(x/t)$ ni un Jones (`u4.py`, test négatif).
- On a aussi l'identité exacte $\mathrm{tr}\,\rho(\gamma\bar\gamma)=2+N_6P^2$.

**Corollaires.**
- *Cas doré (PROUVÉ).*
  - Si $a^*=a+1$, alors $t=-1$. Par le lemme A de la note 50, $\gamma$ est une conjuguée tordue de $U$, et $P(U)=-1$ par calcul direct. On en tire $\rho(\gamma)w_-=e_1-\rho(\gamma\bar\gamma)e_1$, c'est-à-dire le théorème doré.
  - La relation « $K+Q=I$ » de la note 50 n'est donc rien d'autre que Cayley–Hamilton avec $P=-1$.
  - La conjugaison $g$ n'est plus nécessaire dans l'identité vectorielle. Elle ne sert plus qu'à montrer que $P=-1$.
- *Lien avec la réflexion spectrale de l'utilisateur.* Pour $W=U$ : $\mathrm{tr}K=\det K=-N_6=1-u^2-u^{-2}$, et $\mathrm{tr}Q=2+N_6=1+u^2+u^{-2}$. C'est exactement ce qu'il a calculé.
  - En général, $\det K=-N_6$ et $\mathrm{tr}K=N_6P$. Donc « $\mathrm{tr}K=\det K$ » équivaut à $P=-1$, ce qui caractérise la classe dorée.
- *Identité polarisée (PROUVÉ ; CALCULÉ 148/148).* Avec $A=\rho(\gamma)Z$, $B=\rho(h)Z$ et la relation $AB+BA=\mathrm{tr}A\,B+\mathrm{tr}B\,A+(\mathrm{tr}AB-\mathrm{tr}A\,\mathrm{tr}B)I$, on obtient pour tous $\gamma,h$ :
$$P(\gamma)J(h)+P(h)J(\gamma)=\Sigma(\gamma\bar h)+\Sigma(h\bar\gamma).$$
  - Pour $h=L_m$, on a $P(L_m)=0$ et $J(L_m)=J_{T(2,m)}$, d'où $P(\gamma)\,J_{T(2,m)}=\Sigma(\gamma L_{-m})+\Sigma(L_m\bar\gamma)$.
  - Le Jones torique apparaît donc naturellement, mais je n'ai pas réussi à en tirer les familles F (voir §3).

## 2. Nouvelles familles F4 et F5 — LEAN (identités de mots), CALCULÉ (normalisation)

**F4** ($n\ge2$, $0\le x\le n-1$). On a $s/a=[n,1,x,n-1-x,1,n]$ et $s/b=[n+1,n-1-x,1,x,n+1]$, avec
$$s=n^3x+n^3-n^2x^2+n^2x+2n^2-2nx^2-nx+n-x^2-x+1,\quad a=(n-x)(nx+n+x+2),\quad b=(x+1)(n^2-nx+n-x-1),\quad a-b=n+1.$$

**Théorème (LEAN `F4_vec`, `F4_laurent`, pour tous $n,x\in\mathbb Z$).**
$$\rho(w_{J4})w_-=\lambda e_1+u^{-1}\rho(w_{K4})e_1,\qquad \lambda=\frac{u^nN_6-u^{-n-2}}{\delta}=-u^{-1}J(L_{-(n+1)}).$$
Le défaut est le même que celui de F1, et **ne dépend pas de $x$**.

**Inclusion de F1.** Pour $x=0$ ou $x=n-1$, on retrouve F1 : $[n,1,0,n-1,1,n]=[n,n,1,n]$, qui est le renversé de $[n,1,n,n]$.

**Contrôles et limites.**
- **Tests numériques (CALCULÉ).**
  - Les mots ont pour matrices les $\gamma$ normalisés de `lib.gam` : 1027/1027 pour $n<45$, plus F5 (`cover2.py`).
  - Le JS est exact : 252/252 (`f4b.py`).
  - Dans le moule $[n,1,x,y,1,n]\leftrightarrow[n+1,y,1,x,n+1]$, le JS vaut exactement quand $x+y=n-1$. Sinon, même $s$ échoue : 66 cas sur 66 de chaque côté (`f4.py`).
- **Ce qui n'est pas en Lean.** Le théorème « mots quelconques » avec la normalisation $0<a^*<s$, à la manière de `F3_main`, n'est pas formalisé. C'est routinier (`SLZ_eq_of_col`, `J_congr`), mais ce n'est pas fait.

**F5** ($q\ge2$). On a $[q,q+1,1,q,q-1,q+2]\leftrightarrow[q,q+3,q-1,q,q+2]$, avec $\lambda=+u^{-1}J(L_{-(q+1)})$ (LEAN `F5_vec`, `F5_laurent`). Contrôle numérique : 10/10 pour $q\le11$ (`f5.py`).
- **F5 est rigide.** Dans le moule $[q,k,1,q,k-2,q+2]$, seul $k=q+1$ marche (56 échecs sur 63).

**Méthode de preuve.** C'est la même que pour F3 (`field_simp; ring` en $u$, $X=u^n$, $Y=u^x$). Ce sont des identités brutes, pas un concept.

## 3. Résultats négatifs (gardés)

1. **Le mécanisme « une réflexion quantique » ne donne que la famille dorée (PROUVÉ).**
   - Le théorème U donne $J(\gamma)=\Sigma(\gamma\bar\gamma)/P$, où $\gamma\bar\gamma$ a pour coin $s\,t$. On n'a un JS avec le même $s$ que si $|t|=1$, ce qui est la famille dorée.
   - Remplacer $\gamma$ par $\gamma T^j$ change $t$ en $t-js$. Ce n'est utile que si $a^*\equiv a\pm1$, ce qui est encore la famille dorée.
   - Puissances $N^k$ de la glissée $N=\gamma\varepsilon$ : Chebyshev donne $\rho(N^{2k})e_1\in\mathrm{span}(e_1,\rho(\gamma)w_-)$, avec un coin $F_{2k}(t)\,s$ (suites de Lucas). Pour retrouver le même $s$, il faut $F_{2k}=\pm1$, ce qui ne se produit que pour Fibonacci, c'est-à-dire la famille dorée.
2. **Aucune propagation par la conjugaison tordue ou par des multiplications (PROUVÉ).**
   - L'identité vectorielle n'est stable par $\gamma\mapsto g\gamma h$ que si $g,h\in\langle T\rangle$, car il faut que $\rho(g)e_1\parallel e_1$ et que $\rho(h)w_-\parallel w_-$.
   - Le long d'une orbite tordue, la seule identité transportée est celle du théorème U.
   - Les familles F ont des traces tordues qui varient le long de la famille : $-32,-56,-86$ pour F3 avec $p=3$. Elles ne sont donc pas des orbites tordues.
3. **Aucune relation matricielle fixe** (CALCULÉ, `e1.py`, `e6.py`, `e7.py`, `e10.py`, `e11.py`).
   - $D=\gamma_b^{-1}\gamma_a\bar\gamma_a$ et $\gamma_a\bar\gamma_a\gamma_b^{-1}$ ont des traces qui croissent comme $s\,t$ (F3 (3,1) : 8895).
   - Il n'y a pas de $c$ petit (entrées $\le7$) avec $\gamma_b=\gamma_a c\bar\gamma_a c'$ et $c'$ petit, ni pour F1, ni pour F2, ni pour F3.
   - On trouve des relations **linéaires** uniformes, par exemple pour F1 : $\gamma_b=L_1T^{n+1}S\,\gamma_a\,L_n$. Mais il ne s'agit que de manipulations de fractions continues, et pour F3 la matrice de droite dépend de $k$.
4. **Le défaut n'est pas en général un Jones rationnel** (CALCULÉ, $s<600$, `e2.py`, `e3.py`). Sur 1268 paires exactes :
   - 918 ont pour $\lambda$ le Jones d'un rationnel de déterminant $|a-b|$ ;
   - 350 non, et pour 338 d'entre elles $\lambda$ n'est pas non plus un $\Sigma$ rationnel.
5. **Pas d'« enveloppe » libre** (CALCULÉ, `an2.py`, `wrap.py`). Des cœurs locaux de fractions continues reviennent avec des flancs différents, par exemple $(1,1,3)\leftrightarrow(5,1)$ pour F3(3,1), $s=739$ et $s=865$. Mais avec des flancs libres, $s$ ne coïncide plus (119 échecs sur 124). Il n'y a pas d'analogue libre de $g\,U\bar g^{-1}$.
6. **Reformulation (PROUVÉ, par Plücker), sans en tirer de preuve.**
   - Pour toute paire JS, $\lambda=-u^{-1}J(\gamma_b^{-1}\gamma_a)/J(\gamma_a)$.
   - Un défaut torique équivaut donc à $J(\gamma_b^{-1}\gamma_a)\propto J_{T(2,m)}\,J(K_a)$ : un entrelacs rationnel de déterminant $s|m|$ aurait le Jones de la somme connexe $T(2,m)\#K_a$.
   - Exemple : pour F3, $\gamma_b^{-1}\gamma_a$ a pour fraction continue $[1,p-2,1,k,p,k+p,1,p-1]$, qui commence par un bloc $T(2,p)$. Mais le reste n'est pas $K_a$ (`e9.py`).

## 4. Census $s<3000$ — CALCULÉ (`census3.py`, `cover2.py`)

**Répartition.** Il y a 767 classes JS, regroupées par $(s,\text{Jones normalisé})$.

| | Classes | Défaut torique |
|---|---|---|
| Dorées | 395 | toutes |
| Non dorées dans F1/F2/F3 | 70 (dont 12 aussi dans F4) | toutes |
| Non dorées nouvelles, dans F4 | 19 | toutes |
| Non dorées nouvelles, dans F5 | 3 | toutes |
| Non dorées, torique non expliqué | **31** | oui |
| Non dorées, défaut non torique | **249** | non |

- Sur les 302 classes restantes de la note 55, F4 et F5 en expliquent 22. Il en reste **280**.
- **Régularité.** Toutes les paires exactes à défaut torique avec $|m|\ge2$ vérifient $s\equiv\pm1 \pmod m$, $m=a-b$ : 2062/2062. Je n'ai pas de preuve. C'est cohérent avec F1, F4 ($s\equiv1$), F2, F3 et F5.
- **Les 31 toriques restantes.**
  - Elles ont surtout $|m|=3$ ou 4 : des cœurs proches de F3 avec $p=3$, mais des flancs variés.
  - On trouve aussi la famille $m=-10$ à $s=2101$, 2401, 2501 : $[1,8,1,y,z,1,9]$, $y+z=7$, sans doute la partie $n=9$ d'une autre famille à deux paramètres que je n'ai pas testée.

**CONJECTURÉ.** Les défauts toriques viennent de familles à plusieurs paramètres du type F4, dont le défaut ne dépend que de $m=a-b$, avec la contrainte $s\equiv\pm1 \pmod m$. Le mécanisme n'est pas identifié.

## 5. Fichiers (`/home/claude/note56_mech/`)

- **Bibliothèques.** `base.py`, `lam.py` (calcul de $\lambda$, identification rationnelle).
- **Théorème U.**
  - Vérifications numériques : `u1.py`, `u3.py`, `u4.py`, `u5.py` (U, polarisée, $\tau^2$, $P$).
  - Symbolique : `sym1.py`, `lean_coef.py`.
- **Explorations négatives.** `e1.py`–`e11.py`, `wrap.py`, `an2.py`.
- **Census.** `census3.py` (produit `census3.pkl`, environ 11 min), `an1.py` (régularité $s\equiv\pm1$), `cover2.py`, `e8.py`.
- **F4 et F5.** `f4.py`, `f4b.py`, `f4sym.py`, `f5.py`, `f5sym.py`.
- **Lean.**
  - `lean/Mech.lean` contient `univ_vec`, `univ_vec_word`, `univ_laurent`, `univ_laurent_top`, `F4_vec`, `F4_laurent`, `F5_vec`, `F5_laurent`.
  - Il importe `F3` et `Golden` de la note 55.
  - Compilation : `lean/compile.sh`, qui écrit `lean/compilation.log` (8 s, 0 erreur, axiomes standard).
