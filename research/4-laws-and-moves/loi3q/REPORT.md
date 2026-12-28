# Lois de congruence pour $s=Lq$ : ce qui est prouvé, ce qui ne l'est pas

> **Correction (audit du 28 déc. 2026, `../arbitre2/AUDIT.md`).** Le § 4.3 (« aucun invariant de congruence ne peut suffire ») est étiqueté PROUVÉ, mais ce n'est qu'un **argument esquissé** : à lire comme CONJECTURÉ.


*Agent « loi3q », 28 déc. 2026. Dossier : `/home/claude/note45/loi3q/`. Rien n'a été écrit ailleurs ni publié.*
Statuts : **PROUVÉ**, **CALCULÉ** (calcul exact sur une plage finie), **CONJECTURÉ**. Nous ne revendiquons aucune nouveauté.

Notations. $q$ est premier, $q\ne L$. Une coïncidence non triviale en $s$ est une égalité $S_{a/s}=S_{b/s}$ avec $a\not\equiv b$ et $ab\not\equiv-1 \pmod s$. Les fractions continues $[\dots]$ sont régulières, celles de $a/s\in(0,1)$.

**Bilan en une phrase.** Le sens « si » est **prouvé** pour $3q$, $4q$, $5q$, et aussi pour les nouvelles lois $7q$ et $11q$. Le sens « seulement si » n'est **pas prouvé**. Nous avons trouvé l'invariant qui le porte numériquement ($S \bmod \Phi_3^3$), et l'explication structurelle de la coupure entre $L\le5$ et $L\ge7$ (les groupes triangulaires finis).

---

## 1. Sens « si » pour 3q, 4q, 5q — PROUVÉ

**Théorème B** (briques). Les deux identités sont refaites ici en variables indépendantes $P=q^p$, $M=q^m$ (`thB_sym.py`, `symlib.py`, conversion régulière → négative vérifiée pour les deux parités) :
- $S_{[p+1,p-2,1,m,p]}=S_{[p-1,1,m,p+1,p-1]}$, avec $s=p\,(p^2(m+1)-1)$ ;
- $S_{[p+1,p-1,m,1,p-1]}=S_{[p,m,1,p,p-1]}$, avec $s=p\,(p^2(m+1)+1)$.

Ces formules valent pour $p\ge3$ et $m\ge1$ (tous les chiffres sont $\ge1$). La non-trivialité est prouvée dans briques et confirmée par l'arbitre.

**Corollaire (PROUVÉ).** Soit $L\in\{3,4,5\}$ et $q$ premier avec $q\equiv\pm1\pmod{L^2}$. Alors $Lq$ a une coïncidence non triviale, sauf pour $(L,q)=(4,17)$.

*Preuve.* Écrivons $q=L^2(m+1)\mp1$. La condition $m\ge1$ équivaut à $q\ge 2L^2\mp1$. Les entiers plus petits de la bonne classe sont $L^2\mp1$, c'est-à-dire $8, 10$ pour $L=3$, $15, 17$ pour $L=4$, et $24, 26$ pour $L=5$. Le seul nombre premier parmi eux est $17$, avec $L=4$. ∎

**L'exception $4\cdot17=68$.** Elle correspondrait à $m=0$ : le chiffre libre disparaît, et la famille n'existe pas. L'absence de coïncidence en 68 est seulement CALCULÉE (recherche exhaustive exacte, `famif`/script en ligne, 0 classe non triviale). La même recherche confirme l'absence de coïncidence pour $s=14, 22, 35, 55$.

## 2. Nouvelles lois prouvées (sens « si ») : 7q et 11q

**Familles à une case (PROUVÉ).** Le lemme « deux valeurs consécutives de la case suffisent » est prouvé dans briques §2.1 et confirmé par l'arbitre. Avec lui, chaque famille ci-dessous est une identité pour tout $t\ge0$. Chacune a été revérifiée en polynômes **exacts** (`famif.py`), avec un dénominateur $s=L\,(q_0+\text{pas}\cdot t)$ et une paire non triviale.

| $L$ | classe de $q$ | famille ($t$ ajouté à la case soulignée) | $q_0$ |
|---|---|---|---|
| 7 | $q\equiv1 \pmod{14}$ | $[3,2,\underline1,1,1,1,4]\sim[2,3,\underline1,1,3,1,2]$ | 29 |
| 7 | $q\equiv9 \pmod{14}$ ($\equiv2 \bmod 7$) | $[1,1,3,\underline1,2,1,4]\sim[1,1,1,4,\underline1,2,3]$ | 23 |
| 7 | $q\equiv5 \pmod{14}$ ($\equiv-2$) | $[1,1,2,1,\underline1,1,1,1,4]\sim[1,1,1,3,1,\underline1,1,1,3]$ | 33 |
| 7 | $q\equiv13 \pmod{14}$ ($\equiv-1$) | $[3,1,1,\underline1,2,1,4]\sim[2,2,1,\underline1,4,1,2]$ | 27 |
| 11 | $q\equiv1,2,9,10 \pmod{11}$ | `famif.py 11` (pas 11), $q_0=23,24,20,21$ | |
| 11 | $q\equiv5,6 \pmod{11}$ | pas 22, $q_0=49$ (classe 5 mod 22) et $39$ (classe 17 mod 22) | |

La famille du coordinateur $[4,1,2,m,3,2]\sim[3,2,m,4,1,2]$, avec $s=7(14m+9)$, est aussi **prouvée** symboliquement (`famC_sym.py`).

**Théorème (PROUVÉ).**
- (7) Si $q\equiv\pm1,\pm2\pmod7$ et $q\notin\{2,5\}$, alors $7q$ a une coïncidence non triviale.
- (11) Si $q\equiv\pm1,\pm2,\pm5\pmod{11}$ et $q\notin\{2,5\}$, alors $11q$ a une coïncidence non triviale.

*Preuve.*
- Les familles couvrent tout premier impair de la classe à partir de $q_0$.
- Les premiers non couverts sont $13$ et $19$ pour $L=7$, et $13$ et $17$ pour $L=11$. Pour eux, une coïncidence explicite est vérifiée en polynômes exacts :
  - $91$ : $(19,32)$ ;
  - $133$ : $(29,36)$ ;
  - $143$ : $(53,64)$ ;
  - $187$ : $(32,43)$.
- Pour $q=2$, c'est le cas $2p$, prouvé impossible. Pour $q=5$, $s=35$ et $s=55$ n'ont aucune coïncidence (CALCULÉ, exhaustif). ∎

L'énoncé original « $7q$ : $q\equiv\pm1,\pm2$, 0 exception » était faux à cause de $q=2$ et $q=5$ (l'arbitre l'avait déjà relevé). Il est maintenant corrigé et prouvé dans le sens « si ».

**Famille C, nouvelle (PROUVÉ, identité symbolique en $Y=q^y$, $T=q^t$).**
$$S_{[y+3,\,y,\,t,\,1,\,y-1,\,1,\,y+1]}=S_{[y,\,1,\,y+1,\,t,\,1,\,y+2,\,y]},\qquad s=L\,(Lt+1),\quad L=y^2+3y+1\quad(y\ge2,\ t\ge1).$$
Elle donne la classe $q\equiv1\pmod L$ pour $L=11,19,29,41,\dots$ Remarque : 7 correspondrait à $y=1$, qui est dégénéré.

## 3. Test du coordinateur : échanges de blocs — CALCULÉ

Le programme `swap.py` énumère les échanges $[A,m,B]\sim[F(B),m,G(A)]$, où $F$ et $G$ prennent l'une des deux écritures, ou le complément. Il garde les paires qui sont égales et non triviales pour $m=1,2$ (ce qui prouve l'identité pour tout $m$), avec des dénominateurs de blocs $\le 2L^2$.
- **$L=3$ et $L=4$.** Avec un $q$ premier possible, on ne trouve que les classes $\pm1 \bmod L^2$ : ce sont les blocs $(1/L,\ (L-1)/L^2)$ du Théorème B. Pour $L=4$, il y a aussi des familles de pas premier à 16, mais leurs $q$ partagent un facteur fixe avec le pas (par exemple $\gcd(249,\text{pas})\neq1$), donc elles ne donnent jamais de $q$ premier.
- **$L=5$.** Mêmes classes $\pm1 \bmod 25$, et aussi des familles $\equiv 22$ et $\equiv 3 \pmod{25}$, et d'autres de pas $\equiv0 \bmod 5$ seulement. Toutes celles qu'on a examinées ont $\gcd(q_0,\text{pas})>1$. Par exemple, $q=511+245k$ est toujours divisible par 7, et $507+270k$ toujours divisible par 3. Ces familles produisent donc des $s=5\cdot(\text{composé})$, et la loi n'est pas contredite.

**Mise en garde.** Le filtre « $\gcd(q_0,\text{pas})=1$ » est indispensable. Sans lui, l'énumération semble contredire la loi $5q$.

Pour $L=7$ et $L=11$, le coordinateur a obtenu de son côté exactement $\{\pm1,\pm2\}$ et $\{\pm1,\pm2,\pm5\}$. C'est cohérent avec nos familles du §2.

## 4. Sens « seulement si » — NON PROUVÉ ; ce qui a été établi

**4.1 Réduction (PROUVÉ).** Par le théorème $s\mid(a-b)(ab+1)$, une paire non triviale pour $s=3q$ vérifie soit $3\mid a-b$ et $q\mid ab+1$, soit l'inverse. Le cas où 3 divise les deux facteurs est impossible, car $a^2\equiv-1 \pmod 3$ n'a pas de solution. Remplacer $b$ par $-b^{-1}$ échange les deux cas. On peut donc supposer $3\mid a-b$ et $q\mid ab+1$.

**4.2 Quel invariant sépare ? (CALCULÉ)** Ici, « séparer » veut dire : pour $q\not\equiv\pm1\pmod9$, aucune paire du type 4.1 ne passe le test sans avoir $S$ égal.

| test (en plus du type 4.1) | plage | fausses paires (bonnes classes exclues) |
|---|---|---|
| $N$, $\sigma_1$ égaux | $q<200$ | nombreuses |
| $N$, $\sigma_1$, $\sigma_2 \bmod 9$ | $q<200$ | 8 classes de $q$ |
| $N$, $\sigma_1$, $\sigma_2 \bmod 27$ (sans $N$ : échec) | $q<200$ | **0** |
| $S \bmod \Phi_9$ seul | $q<150$ | 6 ($N$ différents) |
| $S \bmod \Phi_9$ et $N$ | $q<150$ | **0** |
| $S \bmod \Phi_3^2$ et $N$ | $q<200$ | 18 |
| **$S \bmod \Phi_3^3$ seul** | $q<200$ ; $q<1300$ | **0** ; **6** ($q=491$, $787$, $859$, $1031$, $1229$) |
| $S \bmod (\Phi_3^3, 27)$ | $q<700$ | 2 |

Conclusion. L'information décisive se trouve dans le jet d'ordre 2 de $S$ en $q=\zeta_3$, mais ce jet ne suffit pas seul. Une preuve devra combiner un invariant de ce type avec une donnée globale ($N$, ou l'égalité exacte des $\sigma_k$).

**4.3 Résultat négatif (PROUVÉ, argument).** Aucun invariant **de congruence** ne peut suffire. Par « invariant de congruence », on entend une fonction de $\gamma_a \bmod L_0$, avec $L_0$ fixe, même combinée avec $\sigma_1$ exact.

*Argument.* Dans le cas 4.1, $b\bmod 3q$ est déterminé par $a$, et les résidus de $(b,b^*)$ modulo une puissance de 3 fixée sont « libres ». Pour $q$ assez grand, il existe donc des $a$ avec $(b,b^*)\equiv(a,a^*)\pmod{3^k}$. Pour ces $a$, la condition $\sigma_1$ est automatique, car $b^*-b\equiv a^*-a$ modulo $\mathrm{ppcm}(3q,3^k)>2s$.

C'est confirmé par le calcul : $\rho_u \bmod 3$ en $u=\zeta_{18}$ n'est **pas** de congruence. Les éléments aléatoires de $\Gamma(L)$ ont une image non triviale pour $L=6,18,54,162$ (`congtest.py`).

**4.4 Pourquoi $L\le5$ est spécial (PROUVÉ pour la structure ; le lien avec les lois reste CONJECTURÉ).** On utilise la représentation $\rho_u$ de derivees (P2), avec $\Sigma_a(u)=\rho_u(\gamma_a)_{21}$ et $q=u^2$. En $u=\zeta_{2d}$, on a :
- $\rho(S)^2=-I$ et $(\rho(S)\rho(T))^3=-I$ ;
- $\rho(T)^d=\pm I$, car la valeur propre est $\zeta_{2d}$ et le coin $(u^d-u^{-d})/(u-u^{-1})$ vaut 0.

L'image projective est donc un quotient du groupe triangulaire $(2,3,d)$. Ce groupe est **fini exactement pour $d\le5$** : $A_4$, $S_4$, $A_5$ pour $d=3,4,5$. Pour $d=6$, il est euclidien, et il est hyperbolique pour $d\ge7$.

Ainsi, pour $L=3,4,5$, l'évaluation $S \bmod \Phi_L$ est rigide : c'est une fonction sur un groupe fini, et elle vaut 0 quand $L\mid s$. Pour $L\ge7$, elle ne l'est plus. Cela correspond exactement à la coupure observée : des lois propres à une seule classe modulo $L^2$ pour 3, 4, 5, et beaucoup plus de familles à partir de 7. Nous n'avons pas transformé cette observation en preuve.

## 5. Questions ouvertes
1. Le sens « ⇒ » pour $3q$, $4q$, $5q$. La piste la plus précise est le jet $S \bmod \Phi_L^3$, plus une donnée globale (§4.2). Il s'agit de calculer exactement la déformation d'ordre 2 de $\rho$ au voisinage d'un point d'image finie (groupe $(2,3,L)$).
2. $L=13$ : seule la classe $\pm1$ vient d'échanges courts (le coordinateur l'a observé). Nos familles à une case pour 13 ont des pas $65$, $78$, $91$, jamais 13 ou 26. Le mécanisme n'est pas identifié.
3. Les exceptions $11q$ ($s=4873$, $5357$, $7711$) ne sont pas expliquées.

## Fichiers
- `lib.py` (copie de briques) et `symlib.py` : $S$ symbolique.
- `thB_sym.py` (Théorème B), `famC_sym.py` (famille C et famille du coordinateur pour 7) : preuves symboliques.
- `famif.py` : sens « si » pour $7q$ et $11q$.
- `swap.py` : échanges de blocs.
- `cand.py`, `loc.py`, `sig.py`, `sig2.py`, `phi.py`, `phik.py`, `phikm.py`, `phikm2.py` : invariants (§4.2).
- `cong.py`, `cong2.py`, `congtest.py` : test de congruence (§4.3).
- `ctypes3.py` : types de partage.
- `famL.py`, `famL2.py`, `tmpl.py` : recherche de familles.
