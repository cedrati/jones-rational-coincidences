# Audit adverse de `note50_doree/REPORT.md` (« famille dorée »)

> **Archive, 28 décembre 2026.** Cet audit précède la preuve Lean finale. La phrase « aucun théorème Lean n'énonce $J_a=u^{-1}\Sigma_{a-1}$ » n'est plus vraie : voir [`lean/Golden.lean`](../../../lean/Golden.lean) (`golden_T`, `golden_any`, `golden_converse`). Les chemins `/home/claude/…` désignent l'environnement de travail. F3 ne contient qu'une partie de la famille dorée ($p=2$), et non toute la famille comme écrit plus bas.

*Agent « note52_audit_doree », 28 déc. 2026.*

**Méthode.** Tout le code est réécrit de zéro dans ce dossier, en deux versions :
- un modèle 1 en Laurent exact (`core.py` : `Lrho`) ;
- un modèle 1 évalué modulo $P=2^{61}-1$ en des points aléatoires (`Rep`).

La décomposition d'Euclide est elle aussi refaite. Je n'ai rien écrit dans `note50_doree`. Je n'ai rien poussé ni publié.

Fichiers :
- `core.py`
- `t_main.py`
- `t_big.py`
- `t_lemmas.py`
- `t_misc.py`
- `t_conv.py`
- `t_fam.py`
- `DoreeAx.lean` et `TwistedAx.lean` : ce sont des copies avec `#print axioms`.

## 0. Conventions (vérifiées)

- $\rho(S)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ et $\rho(T)=\begin{pmatrix}u&1\\0&u^{-1}\end{pmatrix}$.
- **ρ est bien un homomorphisme de $SL_2(\mathbb Z)$.** En exact, $\rho(S)^4=I$ et $(\rho(S)\rho(T))^3=\rho(S)^2$.
  - Contrôle numérique : $\rho(gh)=\rho(g)\rho(h)$ sur 300 paires aléatoires.
  - Contrôle : mon mot d'Euclide redonne bien $g$, sur 2000 cas.
- **Objets.** $J=C-\delta D=\mathrm{tr}\rho(\gamma T)-u\,\mathrm{tr}\rho(\gamma)$ : c'est vérifié à la main (D2). $\Sigma=C$.
- **Barre et U.** $\bar g=\varepsilon g\varepsilon$, avec $\varepsilon=\mathrm{diag}(1,-1)$, de sorte que $\bar T=T^{-1}$ et $\bar S=S^{-1}$. $U=ST=\begin{pmatrix}0&-1\\1&1\end{pmatrix}$.
- **Normalisation.** $\gamma_a=(a,b;s,a^*)$ avec $0<a,a^*<s$. C'est cohérent avec le rapport « cases ».

## 1. Vérifications numériques de (T) et de l'identité vectorielle — CONFIRMÉ

| test | résultat |
|---|---|
| Exact, **toutes** les paires dorées $s<3000$ | **789/789** : $J_a=u^{-1}\Sigma_{a-1}$ **et** $A-\delta B=1+u^{-1}A(\gamma_{a-1})$ (ligne du haut) |
| Sous-total $s<1500$ | 389, comme dans le rapport |
| Contrôle négatif : $s<400$, $a$ non doré, $\gcd(a(a-1),s)=1$ | identité vraie dans **0** cas sur 25 614 (le test n'est pas trivialement vrai) |
| $s$ aléatoires dans $[10^4,10^6]$ qui ont une racine dorée | 300 valeurs de $s$, **902/902** racines, 3 points mod $P$ ; 40/40 en exact |
| $s$ jusqu'à $\sim10^{12}$, via $s=t^2+tr-r^2$ | 99/99 (mod $P$, 2 points) |

Les ingrédients ont aussi été testés séparément (`t_lemmas.py`) :
- **Lemme A, formule.** $gU\bar g^{-1}=\begin{pmatrix}qt+qr-pr&q^2+qp-p^2\\t^2+tr-r^2&tq+tp-rp\end{pmatrix}$. C'est une identité sympy exacte, vraie avec l'adjugée, et elle est vérifiée sur 300 $g$ aléatoires. Pour $N=\gamma\varepsilon$, on obtient bien le polynôme caractéristique $x^2+x-1$.
- **Lemme B.** $\rho(\bar g)=E\rho(g)'E$ : 300/300. C'est aussi exact sur $S$ et $T$.
- **Lemme C.** $\rho(g)'^TH\rho(g)=H$ : 300/300, et exact sur $S$ et $T$.
  - **Unicité :** sympy montre que les solutions sont $X=\lambda H$, c'est-à-dire une forme unique à scalaire près. C'est confirmé.
- **Lemme D.** $K+Q=I$ est exact. Les valeurs explicites de $K$ et $Q$ du rapport sont exactes.
- **$\gamma\bar\gamma=-\gamma_{a-1}T^{-1}$** : 789/789, avec le $\gamma_{a-1}$ normalisé.
- **Théorème.** $\rho(\gamma)w_-=e_1-\rho(\gamma\bar\gamma)e_1$ est vérifié pour 300 $\gamma=gU\bar g^{-1}$ **non normalisés**.

## 2. Lecture de la preuve écrite — CONFIRMÉE, avec deux défauts de rédaction

**La chaîne est complète** : A + B + C + D + $\gamma\bar\gamma$ ⇒ identité vectorielle ⇒ (T). Je l'ai refaite :
- $\rho(\gamma)=GPE\,G'^{-1}E$ (lemme B), puis $G'^{-1}=H^{-T}G^TH^T$ (lemme C), puis $G^T=J_0G^{-1}J_0^{-1}$ (car $\det G=1$).
- On a $J_0H^TEw_-=N_6\,e_1$. Mon calcul sympy donne $(u^2-1+u^{-2},0)$, et **non** $\frac{N_6}{\delta}e_1$ comme écrit au point 3.
  - **Défaut de rédaction 1.** Il manque aussi l'étape $H^{-T}=H/N_6$ (car $\det H=\delta^2+1=N_6\ne0$ dans $\mathbb Q(u)$).
  - Ces deux corrections donnent bien $\rho(\gamma)w_-=GKG^{-1}e_1$, avec $K=PEHJ_0^{-1}$.
  - Le facteur $N_6/\delta$ est une coquille, sans conséquence.
- $\gamma\bar\gamma=gU\bar U g^{-1}$, donc $\rho(\gamma\bar\gamma)=GQG^{-1}$. Le lemme D conclut.
- **Corollaire.** On a $\rho(-I)=\rho(S^2)=-I$ et $\rho(T^{-1})e_1=u^{-1}e_1$, donc $\rho(\gamma_a)w_-=e_1+u^{-1}\rho(\gamma_{a-1})e_1$. La ligne 2 donne (T), puisque $e_2^Te_1=0$.
- **Il faut que $\gamma_a$ soit *exactement* $gU\bar g^{-1}$** (et pas $-gU\bar g^{-1}$). Le lemme A le donne pour $a^*=a+1$ dans $\mathbb Z$.

**Les « colles » faites à la main sont toutes justes** :
- ρ est un homomorphisme (relations vérifiées) ;
- la barre et ' sont des automorphismes, donc B et C passent des générateurs à tout le groupe ;
- dictionnaire D2 ;
- $\det\rho(g)'=1$.

**Hypothèses.** Aucune hypothèse cachée.
- $a(a+1)\equiv1$ force $s$ impair et $a\notin\{0,1,s-2,s-1\}$ (sinon $s=1$). On a donc $2\le a\le s-3$ et $a^*=a+1<s$.
- $(a-1)(a+2)\equiv-1$ donne automatiquement $\gcd(a-1,s)=1$.
- Le $\gamma_{a-1}=(a-1,\,a-1-b;\,s,\,s-a-2)$ est bien normalisé ($0<a-1$ et $0<s-a-2<s$).
- **Défaut de rédaction 2.** Le mot « exactement » dépend de cette normalisation. Changer de représentant $a^*+ks$ multiplie $C$ par $u^k$. Il faudrait le dire.

## 3. Lean — CONFIRMÉ, avec une portée à préciser

- **Compilation et axiomes.** `Doree.lean` et `Twisted.lean` compilent sans erreur (`lean -M 5500`, LEAN_PATH sans /tmp/ol, environ 11 s et 4 s). Il n'y a que des avertissements de linter.
  - `#print axioms` donne [propext, Classical.choice, Quot.sound] pour les 10 théorèmes.
  - Il n'y a aucun `sorry`, `admit` ni `native_decide`.
- **Fidélité des énoncés.**
  - `unit_T`, `unit_S`, `bar_T`, `bar_S`, `golden_relation` et `classical_gg` sont fidèles. Ils sont énoncés sur un corps quelconque, ce qui est plus général.
  - `golden_vector` est **plus fort** que nécessaire : il suppose seulement que $G_2$ vérifie $G_2^THG=H$. Mais il utilise `adjugate G2` au lieu de $G_2^{-1}$, donc il faut $\det G_2=1$ (c'est une colle signalée). L'énoncé n'est pas vacuitaire, puisque $G_2=\rho(g)'$ satisfait l'hypothèse.
  - `golden_is_twisted` prouve l'existence de $(p,q,r,t)$ dans la **formule** `Tw`. Lean ne vérifie pas que `Tw` est égal au produit matriciel $gU\bar g^{-1}$. Je l'ai vérifié par sympy (identité polynomiale), donc c'est un trou de formalisation mineur, mais réel.
- **Ce qui manque dans Lean :**
  - toute la colle (ρ, multiplicativité, D2, normalisation) ;
  - l'assemblage final du théorème (T). Aucun théorème Lean n'énonce $J_a=u^{-1}\Sigma_{a-1}$.
  - Le rapport le dit honnêtement.

## 4. Réciproque et identité « bonus »

**Réciproque.** Elle n'est **PROUVÉE que pour l'unité $\pm u^k$**.
- Le calcul « T1 ⇒ $a^2+a-1\equiv0$ » est juste. J'ai refait la multiplication par $a(a-1)$, qui est réversible car $a$ et $a-1$ sont des unités.
- **Trou : le cas miroir $J_a\sim\Sigma_{a-1}'$ n'est pas couvert par la preuve.**
  - On a $\Sigma'_{a-1}=\Sigma_{1-a}$, et la pente donne alors $2a^3-3a^2+a-1\equiv0$. Ce n'est **pas** la condition dorée : cette congruence est satisfaite par 231 couples $(s,a)$ pour $s<900$.
  - Pourtant, pour $s<900$, il n'y a **aucune** coïncidence miroir non dorée (`t_conv.py` : 235 directes, toutes dorées ; 1 miroir, $s=5$, dorée).
  - Le cas miroir est donc CALCULÉ seulement ($s<900$ chez moi, $s<700$ dans le rapport). La formule « unité quelconque » doit être restreinte à $\pm u^k$, ou il faut ajouter un argument, par exemple via la version exacte T2 ou le support.

**Identité bonus.** $w_-=\rho(U^{-1})e_1-\rho(\bar U)e_1$ est vrai : c'est un calcul de deux lignes, qui donne $(1,-u)-(0,-u^{-1})$. Donc $J(\gamma)=\Sigma(\gamma U^{-1})-\Sigma(\gamma\bar U)$ pour tout $\gamma$, ce qui est confirmé numériquement (300/300). En revanche, l'identité est **triviale**, et sa lecture doit être nuancée :
- $\gamma U^{-1}$ a pour coin $s-a^*$, et $\gamma\bar U$ a pour coin $-a^*$.
- Ce sont donc des « dénominateurs » de fractions **de dénominateurs $s-a^*$ et $a^*$**, pas de dénominateur $s$.
- C'est très proche, dans la forme, de la récurrence de Wakui $(a,p)_q=J_{p/a}+q(a-r,r)_q$, et de $J=q\mathcal R+(1-q)\mathcal S$. Une équivalence est probable, mais je ne l'ai pas démontrée.
- Je ne la présenterais pas comme une découverte.

## 5. Familles F1, F2, F3 (`t_fam.py`) — CONFIRMÉES, avec une correction

- **F1** : 38/38 pour $2\le n\le39$, toujours avec $s=n(n+1)^2+1$. Toutes sont directes (unité $u^{-1}$) et non dorées. Le cas $n=2$ donne $s=19$, alors que le rapport cite « 49, 101… » comme exemples.
- **F2** : 37/37 pour $3\le n\le39$ ; seul $n=3$ ($s=11$) est doré. C'est conforme au rapport.
- **F3** : 210/210 pour $2\le p,k\le15$ (avec $k\ge1$), et $b\equiv a+p$ partout.
  - **Correction : toute la ligne $p=2$ est dorée** (15 cas, par exemple $31/12$, $59/25$, $95/42$). F3 n'est donc pas une famille « parmi les 382 non dorées ». **Elle contient la famille dorée ($p=2$) comme cas particulier.**
  - C'est plutôt une bonne nouvelle : **F3 est un candidat naturel de généralisation du théorème** (paramètre $p$ ; pour $p=2$, $b=a+2\equiv-(a-1)^{-1}$).
- Je n'ai pas audité le « défaut λ » (229/382), les motifs de fractions continues, ni l'affirmation « unité commune à tous les JS ».

## 6. Littérature (recherche web seulement)

- **Kogiso et al., arXiv:2403.08446.**
  - (4.3) : $J_\alpha=q\mathcal R_\alpha+(1-q)\mathcal S_\alpha$.
  - (4.4) : Wakui.
  - Aucune égalité entre $J$ et le $\mathcal S$ d'un **autre** rationnel de même $s$. Pas de nombre d'or. Lu jusqu'à 100 000 caractères sur 101 690.
- **Lawrence–Rosenstein, arXiv:2105.13897.** Ils utilisent les vecteurs de crochet de Kauffman des (2,2)-enchevêtrements. Il n'y a ni forme hermitienne, ni conjugaison tordue, ni nombre d'or, ni JS dans la partie lue (100 000 caractères sur 585 000).
- **Squier 1984** ([AMS](https://www.ams.org/proc/1984-090-02/S0002-9939-1984-0727232-8/)) est la bonne source pour l'unitarité. Le lemme C en est le cas $B_3\to SL_2$, et ce cas est élémentaire.
- **arXiv:2607.22308** (*Nuancing the uniqueness of q-rationals*, 2026) relie des numérateurs (q,0)-déformés à Jones. Il n'y a rien sur le nombre d'or ni sur $a^2+a\equiv1$.
- **Bilan.**
  - Je n'ai trouvé (T) nulle part. Nouveauté **plausible, non garantie** : la recherche est limitée, et Wakui n'a pas été lu dans le texte original.
  - L'identité bonus est probablement une variante de formules connues.

## Verdict par point

| point | statut |
|---|---|
| (T) et identité vectorielle | **Confirmé** : exact sur 789 cas, $10^6$ et au-delà mod $P$ ; preuve écrite correcte et complète |
| Lemmes A, B, C, D, $\gamma\bar\gamma$ | **Confirmés**, chacun séparément |
| Rédaction | coquille $N_6/\delta$ (c'est $N_6$) ; étape $H^{-T}=H/N_6$ omise ; dépendance de « exactement » à la normalisation non dite |
| Hypothèses | aucune cachée ($s$ impair et $\gcd(a-1,s)=1$ sont automatiques) |
| Lean | compile, axiomes standard ; énoncés fidèles ; le lien `Tw` ↔ produit matriciel n'est pas dans Lean, ni l'assemblage final |
| Réciproque | prouvée pour l'unité $\pm u^k$ ; **cas miroir seulement CALCULÉ** |
| Bonus | vrai, trivial, probablement proche de Wakui/Kogiso : ne pas survendre |
| F1, F2 | confirmées |
| F3 | confirmée, mais **contient la famille dorée ($p=2$)** |
| Littérature | rien trouvé sur (T) |
