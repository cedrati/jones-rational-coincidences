# Le théorème doré (T) en Lean, assemblé de bout en bout

> **Archive.** Ce sont les notes de travail de la preuve Lean. Les fichiers compilés sont dans [`lean/`](../../../lean/) du dépôt, et leur journal dans [`lean/compilation_golden.log`](../../../lean/compilation_golden.log). Les chemins locaux (`deps/`, `build/`, `/home/claude/…`) renvoient à l'environnement de travail.

*Agent « note54_lean_doree », 28 déc. 2026. Lean 4.37.0, Mathlib `b19a33db`. Il n'y a ni `sorry`, ni `native_decide`, ni axiome ajouté. `#print axioms` ne donne que `[propext, Classical.choice, Quot.sound]` pour les 12 théorèmes affichés. Le journal de compilation complet, avec les versions, les commandes et les SHA-256, est dans [`compilation_golden.log`](../../../lean/compilation_golden.log).*

## Ce qui est prouvé

Les définitions sont celles du dépôt, copiées telles quelles (c'est vérifié par `cmp` dans le journal) :
- `rep` est la représentation, avec $S\mapsto\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ et $T\mapsto\begin{pmatrix}u&1\\0&u^{-1}\end{pmatrix}$, sur $\mathbb Z[u,u^{-1}]$ ;
- `m` est la matrice entière d'un mot ;
- `J w = tr ρ(wT) − u·tr ρ(w)` (`Counterexample.lean`).

La seule définition nouvelle est `Sig w := (rep uL w) 1 0`, le coin inférieur gauche $\Sigma=C$.

### 1. `golden_T` : le théorème (T), exactement

> Soient $s\ge2$ et $0<a<s$ avec $s\mid a^2+a-1$. Soient $w$ et $w'$ deux mots **quelconques** tels que :
> - la matrice de $w$ a pour première colonne $(a,s)$, avec un coin inférieur droit $a^*\in\,]0,s[$ ;
> - la matrice de $w'$ a pour première colonne $(a-1,s)$, avec un coin inférieur droit $(a-1)^*\in\,]0,s[$.
>
> Alors
> $$J(w)=u^{-1}\,\Sigma(w')\quad\text{exactement},\qquad A(w)-\delta B(w)=1+u^{-1}A(w')\quad(\text{ligne du haut}).$$

- **Fidélité à l'énoncé.** C'est l'énoncé du rapport de la note 50, avec la normalisation du rapport « cases » (§0) : $\gamma_a=(a,b;s,a^*)$ avec $0<a,a^*<s$. Le coin inférieur gauche est $\Sigma_a=C$, et $J_a=C-\delta D=\mathrm{tr}\,\rho(\gamma T)-u\,\mathrm{tr}\,\rho(\gamma)$.
- **Normalisation.** Elle est maintenant explicite dans les hypothèses. Lean en déduit lui-même `norm_a` et `norm_prev` : $a^*=a+1$, $(a-1)^*=s-a-2$, $b=(a^2+a-1)/s$. Il en déduit aussi que $a\ne s-1,\,s-2$, ce qui sert à placer $s-a-2$ dans $]0,s[$.
- **Choix des mots.** L'énoncé vaut pour **tous** les mots qui représentent ces matrices, parce que `rep` ne dépend que de la matrice (point 3).

### 2. `golden_any` : sans normalisation, avec l'unité exacte

Pour des mots quelconques dont les premières colonnes sont $(a,s)$ et $(a-1,s)$, sans condition sur les autres entrées, on a
$$J(w)=u^{-1-\lfloor d/s\rfloor-\lfloor d'/s\rfloor}\,\Sigma(w'),$$
où $d$ et $d'$ sont les coins inférieurs droits. On retrouve (T) exactement quand $0<d,d'<s$. C'est la dépendance au représentant $a^*+ks$ que l'audit demandait d'écrire.

### 3. `rep_congr` (fichier `Presentation.lean`) : ρ passe au quotient $SL_2(\mathbb Z)$

$$m(w)=m(w')\ \Longrightarrow\ \rho_u(w)=\rho_u(w'),$$
pour tout anneau commutatif et toute unité $u$. C'était la « colle » principale qui manquait.

- **La preuve.** C'est la présentation classique $\langle S,T\mid S^4=1,\ (ST)^3=S^2\rangle$, prouvée par une forme normale d'Euclide `psi`. La récurrence porte sur $|c|$, avec `Int.fdiv`, qui est compatible à la fois avec $T$ et avec le signe.
- **Le résultat.** On obtient $\psi(m(w)X)=\varphi(w)\psi(X)$ pour tout morphisme $\varphi$ vers un groupe où $s^4=1$ et $(st)^3=s^2$.
- **Le seul point non trivial** est `psi_S`. Il se démontre par récurrence sur $|a|+|c|$, avec un seul pas utilisant la relation $sts=t^{-1}st^{-1}$.
- **Corollaire `exists_word`.** Toute matrice de $SL_2(\mathbb Z)$ est la matrice d'un mot.
- **Corollaires `J_congr` et `Sig_congr`.** $J$ et $\Sigma$ sont des fonctions de la matrice.
- **Mathlib.** Je n'ai pas trouvé cette présentation dans Mathlib `b19a33db` (grep).

### 4. `golden_converse` : la réciproque pour une unité $\pm u^k$

Soient $w$, $w'$ des mots de premières colonnes $(a,s)$ et $(a-1,s)$, avec $s\neq0$. Si $J(w)=\pm u^k\,\Sigma(w')$, alors $s\mid a^2+a-1$. Aucune normalisation n'est nécessaire.

La preuve suit l'argument de pente, écrit avec la barre $u\mapsto u^{-1}$ comme dans la note A, sans dérivée :
- $\bar J-J=\delta\,\mathrm{tr}$ (lemme `J_bar` de la note A) ;
- $\bar\Sigma-\Sigma=\delta\,(A-\bar D)$ (`Sig_bar`, par l'entrelaceur `Mx`) ;
- $u^k-u^{-k}=\delta P$, avec $P(1)=k$.

En $u=1$, on obtient d'abord le signe $+$. On obtient ensuite $a+a^*\equiv-(k s)+(a-1)-(a-1)^*$, puis on multiplie par $a(a-1)$.

### 5. Exemples (compilés)

- `example_5` : $J(W[-3,-2])=u^{-1}\Sigma(W[-6,0,1])$, avec les matrices $(2,1;5,3)$ et $(1,0;5,1)$. C'est $s=5$, $a=2$, le nœud de huit.
- `example_11` : $J(W[-4,-3])=u^{-1}\Sigma(W[-6,-2])$, avec les matrices $(3,1;11,4)$ et $(2,1;11,6)$.
- `example_not_7` : pour $s=7$ et $a=3$ (cas non doré), aucune égalité $J(w)=\pm u^k\Sigma(w')$ n'est possible.

## L'assemblage, et les trous de l'audit (note 52)

| étape | où | statut |
|---|---|---|
| ρ bien définie sur $SL_2(\mathbb Z)$ | `Presentation.lean` : `rep_congr` | **nouveau, prouvé** |
| toute matrice est un mot ($g$ existe) | `exists_word` | **nouveau, prouvé** |
| lemme A (descente d'Euclide, formule `Tw`) | `Twisted.lean` (note 50), sans modification | repris |
| **lien `Tw` ↔ produit $gU\bar g^{-1}$** (trou de l'audit) | `m_twist` | **fermé** |
| barre sur les mots : $\rho_u(\bar g)=E\rho_{1/u}(g)E$, $m(\bar g)=\varepsilon m(g)\varepsilon$ | `rep_barW`, `m_barW` | **prouvé pour tous les mots** (et non plus seulement pour les générateurs) |
| unitarité $\rho_{1/u}(g)^TH\rho_u(g)=H$ | `unitary` | **prouvé pour tous les mots** |
| identité vectorielle générique | `golden_vector` (note 50), sans modification | repris |
| $\rho(\gamma)w_-=e_1-\rho(\gamma\bar\gamma)e_1$ pour le **mot** $\gamma=gU\bar g^{-1}$ | `vector_twist` | **prouvé** |
| $\gamma\bar\gamma=-\gamma_{a-1}T^{-1}$, sur les mots | `m_twist_bar` (avec `classical_gg`) | prouvé |
| passage de $\mathbb Z[u^{\pm}]$ à son corps des fractions (injectif) | `rep_K`, `alg_inj` | prouvé |
| dictionnaire D2 ($J=C-\delta D$) | `J_eq` (dépôt) | repris |
| normalisation $0<a,a^*<s$ | `norm_a`, `norm_prev`, hypothèses de `golden_T` | **explicite** |
| **énoncé de (T) lui-même** (trou de l'audit) | `golden_T` | **fermé** |

**Les deux défauts de rédaction de la preuve papier** :
- la coquille $J_0H^T\varepsilon w_-=N_6e_1$ ;
- l'étape omise $H^{-T}=H/N_6$.

Ils ne passent pas par Lean. `golden_vector` travaille avec l'adjugée et une matrice $G_2$ quelconque vérifiant $G_2^THG=H$, et `vector_twist` lui fournit $G_2=\rho_{1/u}(g)$. Les corrections restent à faire dans le texte de la note 50.

## Ce que Lean ne dit pas

- **Le lien avec les nœuds.**
  - Lean ne dit pas que `J` est, à unité près, le polynôme de Jones du nœud rationnel. C'est le théorème 4.2 de Lawrence–Rosenstein (cf. `Paper.lean` du dépôt).
  - Il ne dit pas non plus quelle fraction correspond à $\gamma_a$. D'après « cases » §0, le nœud $s/q$ de la note A correspond à $a=-q$.
  - Le même avertissement s'applique à « nœud de huit » dans l'exemple.
- **Le cas miroir de la réciproque.** $J(w)\sim\Sigma(w')'$ (avec $u\mapsto u^{-1}$ sur Σ) n'est pas couvert. Comme le dit l'audit, la pente y donne $2a^3-3a^2+a-1\equiv0$, qui n'est pas la condition dorée. Ce cas reste seulement CALCULÉ.
- **Le cas $J\sim\Sigma(w')$ pour une unité autre que $\pm u^k$.** Il est sans objet : ce sont les seules unités de $\mathbb Z[u^{\pm}]$. Ce fait n'est pas formalisé, d'où l'hypothèse explicite.

## Fichiers

| fichier | contenu |
|---|---|
| [`Presentation.lean`](../../../lean/Presentation.lean) | forme normale `psi`, `psi_T`, `psi_neg`, `psi_S`, `factor`, `rep_congr`, `exists_word` |
| [`Golden.lean`](../../../lean/Golden.lean) | barre, unitarité, `vector_twist`, `m_twist`, `golden_twist`, `golden_T`, `golden_any`, `golden_converse`, exemples |
| `deps/` | copies **identiques** des sources : `Obstruction`, `Parity`, `Orientations`, `Criterion`, `Pair943`, `Counterexample` (note44_pente/staging/lean) ; `NoteA` (note49_leanA) ; `Doree`, `Twisted` (note50_doree/lean) |
| `compile_all.sh` (non archivé) | recompile tout depuis zéro (environ 1 min) et écrit `compilation.log` |
| `env.sh`, `run.sh`, `build_deps.sh` | environnement (`LEAN_PATH` sans `/tmp/ol`, avec `build/`) |

Pour recompiler : `./compile_all.sh`. Chaque fichier se compile avec `lean -M 5500 -o build/X.olean X.lean`, dans l'ordre des dépendances.
