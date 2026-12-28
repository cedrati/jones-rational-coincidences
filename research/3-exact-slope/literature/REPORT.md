# Rapport bibliographique : pente S'(1) des dénominateurs q-rationnels, conjecture arithmétique

Date : 28/12/2026. Sources lues via WebFetch (résumés produits par un modèle auxiliaire, pas une lecture directe du PDF). Les formules citées ont été recoupées sur 2 à 3 extractions indépendantes. Les tests numériques sont en arithmétique exacte (sympy), avec les scripts de ce dossier :
- `test_lasker.py` : S_{a/s} par les matrices ([c]_q, -q^{c-1}; 1, 0) sur la fraction continue négative de a/s+1 ; q-rationnel de MGO par la fraction continue régulière ; vérification de (1), du Thm 1.1, de Lem 6.1 et de Cor 6.2 de Lasker.
- `test2.py`, `test3.py`, `test4.py` : recherche de la convention (fraction, q ou q^{-1}, numérateur ou dénominateur, deux normalisations de la profondeur) sous laquelle les énoncés de Lasker seraient vrais.
- `table.py` : contrôle de la table §2.2 de KMRWY (dénominateurs composés).

---

## A. Lasker, arXiv:2309.10819 (J. Algebra 666 (2025) 733–776, DOI 10.1016/j.jalgebra.2024.10.033)

Titre : « The first and second derivatives of the q-rationals », Justin Lasker (Brown). Version v4 du 18/10/2024.

**Énoncés (paraphrase, notation du papier : [a/b]_q = a(q)/b(q), a(1)=a, b(1)=b, a^{-1} = inverse de a dans (Z/bZ)^×, D = profondeur de Stern–Brocot) :**
- Thm 1.1 : la dérivée de [x]_q en q=1 vaut (x² − x + 1 − 1/b²)/2. **Vérifié numériquement** (71 fractions) ; c'est bien la convention MGO.
- Lemme 6.1 (preuve en Annexe B, récurrence sur l'arbre de Stern–Brocot en quatre cas) : 2·a'(1) = D(a/b)·b + a^{-1} − a, énoncé pour le **numérateur** a(q).
- Cor 6.2 : 2a·b'(1) = 1 − a² + b·a^{-1} + b²(1 − D(a/b)). Il est présenté comme conséquence de Lem 6.1 et du Thm 1.1.
- Convention de profondeur : dans **v4** (Déf. 2.1), D(0/1)=D(1/1)=−1, D(1/2)=0, D(1/3)=D(2/3)=1, donc D = N − 1 sur ]0,1[. Dans **v1**, D(0/1)=D(1/1)=0, D(1/2)=1, D(1/3)=2, donc D = N sur ]0,1[, avec N = (somme des quotients partiels de b/a) − 1 = deg S.

**Tests numériques (44 fractions 0<a<b≤12, a^{-1} ∈ [1,b−1]) :**
- Lu littéralement, avec le numérateur, l'une ou l'autre profondeur et les conventions courantes (x, x+1, 1/x, 1−x, q ou q^{-1}), le Lemme 6.1 est **faux**. Contre-exemple : [1/3]_q = q²/(1+q+q²). La dérivée du numérateur vaut 2, alors que le lemme donne 3 avec la profondeur v1 et 3/2 avec la profondeur v4.
- Avec la profondeur v1 (D = N), le **membre de droite du Lemme 6.1 coïncide exactement avec la dérivée du dénominateur** b(q) : 44/44. C'est mot pour mot notre formule (1), 2S'_{a/s}(1) = N s + a* − a.
- Le Cor 6.2 imprimé est **faux** : 0/44 avec le signe (1−D). Avec le signe (D−1), que donne la dérivation par la règle du quotient, on obtient seulement quelques coïncidences (au plus 10/44 selon la convention). Il donne souvent des valeurs non entières : pour 1/3 il prédit 3/2 alors que b'(1)=3. Un des résumés signale aussi, indépendamment, l'incohérence de signe (1−D) contre (D−1).
- Combinés au Thm 1.1 (vrai), les énoncés corrects sont :
  - dénominateur : 2b'(1) = N·b + a* − a (notre (1)) ;
  - numérateur : 2a'(1) = (N−1)·a + b + k, avec k = (a·a* − 1)/b. Vérifié 44/44 sur le numérateur MGO de [a/b]_q.

**Conclusion pour A.** Le Cor 6.2 de Lasker **n'implique pas** (1) : tel qu'imprimé, il est faux. En revanche, **le Lemme 6.1 de Lasker est notre formule (1)**, à deux glissements près :
1. l'étiquette numérateur/dénominateur est intervertie ;
2. dans la v4 publiée, la profondeur est décalée de 1. Il faut prendre D = N, la convention de la v1, ou D_{v4}+1.

L'annexe B contient donc vraisemblablement une preuve par récurrence sur Stern–Brocot de (1), avec un mauvais étiquetage. Je ne l'ai pas vérifié : je n'ai pas lu l'annexe ligne à ligne. Il est prudent de citer (1) comme « forme corrigée de [Lasker, Lemme 6.1] » et de signaler l'erreur du Cor 6.2.

**Incertitudes.**
1. Lecture par résumés automatiques. Il faut relire visuellement le PDF publié (version J. Algebra), qui peut différer de la v4 arXiv.
2. Le représentant de a^{-1} n'est fixé ni au §6 ni dans l'annexe B. J'ai pris [1,b−1], ce qui est cohérent avec (1).
3. Je n'ai pas vérifié si l'annexe B traite en réalité b(q).

Remarque : ni la conséquence arithmétique (a* − a invariant de S, donc s | (a−b)(ab+1)) ni le lien avec la conjecture de KMRWY n'apparaissent chez Lasker.

## B. Autres travaux sur les dérivées en q=1, le développement en h = log q et les sommes de Dedekind

- **Ovsienko, « The q-deformed cross-ratio: modular invariants and Coxeter friezes », arXiv:2609.10999 (sept. 2026), §6.** Le Thm 6.1 reprend Lasker Thm 1.1. Le Lemme 6.2 donne des récurrences pour la dérivée seconde D2 (x→x+1, inversion, D2(0)=0). Le Thm 6.3 reprend Lasker Thm 1.2, avec une somme de Dedekind généralisée d'Apostol s_3 de poids 4 et sa réciprocité, (6.6)–(6.10). Le §6.4 donne le développement [x]_{e^h} = x + A h + B h² + O(h³), avec A = D1 et B = D2 + D1², formules (6.12)–(6.15) ; B contient −10·s_3(a,b). Tout porte sur la fonction [x]_q, **pas séparément sur le dénominateur**. Rien sur l'inverse modulo b, sur S_{a/s} ni sur la conjecture KMRWY.
- **Lasker Thm 1.2** : la dérivée seconde fait intervenir F(x) = x³/3 − x² + 5x/3 − 1, G(x) = 1 − x et 20·Σ(...) = −20·s_{1,3}(a,b). Lasker conjecture au §7 la forme de la dérivée i-ième, η(a,b)/b^{i+1} + K·s_{1,i+1}(a,b) ; ce n'est pas démontré. Notre s_{2,2} n'apparaît pas tel quel. Par réciprocité et relations entre sommes de poids 4, s_{2,2} et s_{1,3} doivent être reliés, mais je ne l'ai pas vérifié.
- **Sikora** : Lasker (§5) cite une observation de Sikora, [x]_{e^h} = x + (x² − x + 1/2 − 1/(2m²))h + O(h²) pour x = n + 1/m. Source primaire non localisée.
- **Choi–Jun–Lee–Lim**, « Arithmetic of generalized Dedekind sums and their modularity », Open Math. 2018 : sommes de Dedekind généralisées seules, sans q-rationnels.
- **Leclere–Morier-Genoud–Ovsienko–Veselov**, rayon de convergence, arXiv:2102.00891, et **Evans–Veselov–Winn**, « Quantum Kronecker fractions », arXiv:2410.15666 : rayon de convergence, fractions de Kronecker, classification en dénominateur premier. Rien sur S'(1) ni sur l'égalité des dénominateurs.
- **Ovsienko, « q-rationals and dimers », arXiv:2510.16270** : cite seulement Lasker. Aucune formule de degré ni de S'(1), sauf le cas Fibonacci (degré n−2).
- Sans objet ici : arXiv:2607.22308 « Nuancing the uniqueness of q-rationals » (unicité à conjugaison près, variétés de caractères).

## C. Conjecture 1.2 de KMRWY, arXiv:2403.08446 (« conjecture arithmétique »)

**Énoncé.** Pour p premier impair et a, b premiers à p : S_{a/p} = S_{b/p} si et seulement si a ≡ b ou ab ≡ −1 (mod p).

**Ce que contient KMRWY :**
- Le sens « si » est démontré pour tout p ≥ 2 : Thm 3.5, via les Prop. 3.2 et 3.4, puis §4.
- Le Lemme 4.1 reformule la conjecture en termes de numérateurs R_{p/a}.
- (2.12) compte les valeurs distinctes si la conjecture est vraie.
- La table du §2.2 donne les dénominateurs composés ≤ 111 qui ont des coïncidences « exotiques ». **Aucune loi n'y est proposée pour les composés** : ni p = 3q, ni condition modulo 9.
- Ni le degré ni S'(1) ne servent d'invariant.

**Travaux ultérieurs vérifiés :**
- **Ren–Yanagawa**, arXiv:2502.02974 : le Cor 3.4 donne le sens « si » (vw ≡ −1 ⇒ S^♯ égaux) pour tout s. Pour la version gauche S^♭ : Thm 4.7, Prop. 2.14 et Thm 4.12 (palindromie ⇔ r² ≡ −1). **Pas de sens « seulement si ».**
- **Byakuno–Ren–Yanagawa**, arXiv:2603.08439 (spécialisations finies du groupe modulaire q-déformé) : ne traite pas la Conj. 1.2.
- **Miyamoto**, arXiv:2609.33703 (facteurs cyclotomiques et irréductibilité de S_{r/s}). Il démontre une conjecture de BRY sur les facteurs cyclotomiques. Il confirme partiellement la **Conj. 7.9 de KMRWY (irréductibilité de S_{a/p})**, numérotée Conj. 1.2 chez lui : Cor 4.7 / Cor F, Remarque 4.8. **Attention à la collision de numérotation** : ce n'est pas la conjecture arithmétique, que Miyamoto n'énonce pas.
- **Ovsienko**, arXiv:2510.16270 et arXiv:2609.10999 : rien sur la Conj. 1.2.
- Recherches générales (« arithmetic conjecture », égalité des dénominateurs, cas composés) : **aucune preuve, même partielle, du sens « seulement si »**, et aucune classification des dénominateurs composés.

À ma connaissance, l'argument (2) (S' et le degré donnent a* − a, d'où s | (a−b)(ab+1), d'où le sens « seulement si » pour s premier) est donc nouveau. Le recoupement avec le Lemme 6.1 de Lasker porte sur la formule (1), pas sur la conséquence.

**Contrôle de la table KMRWY §2.2 (`table.py`)**, avec les 12 paires (24;5,11), (51;11,20), …, (111;25,34). Pour chacune : S égaux (recalculés), degrés égaux, a* − a = b* − b et s | (a−b)(ab+1). Notre condition nécessaire est donc compatible avec toutes les coïncidences connues.

**Observation (non publiée).** Pour s = 3q dans la table, q mod 9 vaut 8, 8, 1, 8, 1, 8, 1 pour s = 24, 51, 57, 78, 84, 105, 111. Les exceptions sont s = 60, 63 et 99, qui ont d'autres facteurs (4·15, 9·7, 9·11). Cela va dans le sens d'une loi « q ≡ ±1 mod 9 », mais **je n'en ai trouvé aucune trace dans la littérature**.

## Ce qui reste incertain

1. Le texte exact du Lemme 6.1 et du Cor 6.2 dans la version J. Algebra publiée : est-ce un erratum, une profondeur corrigée ou une étiquette corrigée ? Une lecture visuelle est nécessaire.
2. La validité de la preuve de l'annexe B de Lasker, une fois réinterprétée comme portant sur b(q).
3. Le lien précis entre s_{2,2} et le s_{1,3} / s_3 de Lasker et d'Ovsienko : non vérifié.
4. Des prépublications fin 2026 non indexées : je ne peux pas exclure une preuve récente de la conjecture arithmétique.
