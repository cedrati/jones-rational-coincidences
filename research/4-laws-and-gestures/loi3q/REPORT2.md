# Sens « seulement si » des lois 3q, 4q, 5q : ce qui est prouvé

*Agent « loi3q », 28 déc. 2026 (suite de REPORT.md). Dossier `research/4-laws-and-gestures/loi3q/` ; le calcul certifié est dans `cert/`. Rien n'a été écrit ailleurs ni publié.*

## 0. Verdict

- **Pas de preuve pour tout $q$.** Le sens « seulement si » n'est pas démontré en général.
- **Preuve sur un intervalle fini (PROUVÉ, par calcul certifié).** Le sens « seulement si » est démontré pour tous les premiers suivants :
  - $q<100\,000$ pour $3q$ ;
  - $q<50\,000$ pour $4q$ ;
  - $q<40\,000$ pour $5q$.

  Avec le sens « si » (Théorème B, REPORT.md §1), on obtient les **lois complètes sur ces intervalles**.
- **L'exception $4\cdot17$ est prouvée.** Pour $s=68$, aucune paire ne passe même le filtre des invariants prouvés $(N,\sigma_1)$.

## 1. Énoncé

**Théorème (PROUVÉ, calcul certifié).** Soit $q$ premier.
1. Pour $q\ne3$ et $q<10^5$ : $3q$ a une coïncidence non triviale $\iff q\equiv\pm1\pmod 9$.
2. Pour $q<5\cdot10^4$ : $4q$ a une coïncidence non triviale $\iff q\equiv\pm1\pmod{16}$ et $q\ne17$.
3. Pour $q\ne5$ et $q<4\cdot10^4$ : $5q$ a une coïncidence non triviale $\iff q\equiv\pm1\pmod{25}$.

Le cas $q=2$ est couvert par le résultat prouvé « $2p$ : jamais ». Pour $4q$, le cas $q=2$ donne $s=8$, une puissance de 2, et la recherche exhaustive ne trouve aucune coïncidence.

## 2. Preuve

**Sens « si ».** C'est le Théorème B (identités symboliques, `thB_sym.py`), plus l'arithmétique des seuils (REPORT.md §1).

**Sens « seulement si ».** Fixons $s=Lq$. Supposons $S_{a/s}=S_{b/s}$ avec une paire non triviale.

1. **Réduction aux représentants.**
   - D'après [KMRWY, Th. 3.5], $S_{a/s}=S_{-a^{-1}/s}$. On peut donc remplacer $a$ et $b$ par leurs représentants $a\le(-a^{-1}\bmod s)$.
   - Les deux représentants obtenus sont **distincts**. Sinon on aurait $a\equiv b$ ou $ab\equiv-1$, et la paire serait triviale.
2. **Invariants prouvés (Th. 5 et Cor. 6 du README, vérifiés en Lean dans `Exact.lean`).**
   - Les degrés sont égaux. Le degré est $N=\sum(\text{quotients partiels de } s/a)-1$ ; cette identité est prouvée dans AUDIT §1(c).
   - On a $a^*-a=b^*-b$ dans $\mathbb Z$. Cet entier est invariant par $a\mapsto -a^{-1}$ (AUDIT §2).
3. **Énumération.** Le programme `cert/cert3q.cpp` énumère, pour chaque $q$, tous les représentants. Il les regroupe par $(N,\,a^*-a)$, qu'il calcule en entiers exacts.
4. **Séparation rigoureuse.**
   - Pour chaque paire d'un même groupe, le programme évalue $S$ en deux points $x_0$ modulo $P=2^{61}-1$. Il utilise la fraction continue négative obtenue par conversion depuis la régulière (règle prouvée dans AUDIT §1(c)), et la forme close de $M(2)^k$ (AUDIT).
   - Si l'une des deux valeurs diffère, les polynômes sont différents. Cette implication est rigoureuse : la réduction de $\mathbb Z[x]\to\mathbb F_P$ suivie de l'évaluation est un morphisme d'anneaux.
5. **Résultat.** Dans toutes les classes $q\not\equiv\pm1\pmod{L^2}$, **aucune** paire n'a deux valeurs égales. Il n'y a donc aucune coïncidence. ∎

| $L$ | premiers $q$ | paires candidates $(N,\sigma_1)$ | valeurs égales, mauvaises classes | valeurs égales, classes $\pm1$ |
|---|---|---|---|---|
| 3 | 9 590 ($5\le q<10^5$) | 5 243 982 | **0** | 429 138 |
| 4 | 5 132 ($3\le q<5\cdot10^4$) | 1 395 054 | **0** | 32 696 |
| 5 | 4 201 ($3\le q<4\cdot10^4$) | 959 970 | **0** | 7 422 |

Pour $s=68$, il y a 0 paire candidate : le filtre $(N,\sigma_1)$ suffit seul à prouver qu'il n'y a pas de coïncidence.

**Validation du programme.** Pour $s=3q<600$, les 82 paires à valeurs égales sont identiques ligne à ligne aux paires de `eq12000.txt`, que l'arbitre a recalculées de façon indépendante. Pour $3q$, le décompte 4 772 obtenu pour $q<4000$ coïncide aussi avec le recensement. Versions, temps de calcul et SHA-256 du source : `cert/run.log`.

**Réserve honnête.** La rigueur repose sur la correction d'un programme C++ d'environ 100 lignes, relu mais non vérifié formellement. Seule la direction « valeurs différentes ⇒ polynômes différents » est utilisée, et c'est la direction sûre. Les égalités de valeurs dans les bonnes classes ne sont pas certifiées (une collision de hachage reste possible), mais elles ne servent pas à la preuve.

## 3. Ce qui manque pour tout $q$, et les pistes testées

- **Un invariant en forme close.** Il faudrait un invariant $I(a,s)$, explicitement calculable et prouvé invariant, tel que, pour une paire avec $3\mid a-b$ et $q\mid ab+1$, l'égalité $I(a)=I(b)$ force $q\equiv\pm1\pmod 9$.
- **Aucun invariant de congruence ne suffit.** Une fonction de $\gamma_a \bmod L_0$, même avec $\sigma_1$ exact, ne peut pas convenir (REPORT.md §4.3).
- **Le développement de $S$ en $\zeta_3$ ne suffit pas seul.** $S \bmod \Phi_3^3$ laisse passer de fausses paires à partir de $q=491$.
- **Les dérivées en 1 non plus.** Le triplet ($N$, $\sigma_1$, $\sigma_2 \bmod 27$), qui semblait suffire pour $q<200$, **échoue plus loin**. Le calcul certifié imprime des paires non séparées par $\sigma_2 \bmod 27$, par exemple $s=11967$, $(4121,5228)$ (CALCULÉ, résultat négatif).
- **Une donnée globale semble nécessaire.** Une preuve devra combiner le degré $N$, qui n'est pas de nature arithmétique, avec une information 3-adique fine. Nous n'avons pas trouvé une telle combinaison.
- **Piste structurelle (CONJECTURÉ).** En $u=\zeta_6$, l'image de $\rho_u$ est finie (le groupe tétraédral binaire). Les développements d'ordre 1 et 2 de $\rho$ autour de ce point sont des cocycles de $SL_2(\mathbb Z)$, du type sommes de Dedekind pour le noyau. Il faudrait leurs formules exactes, comme le lemme r de derivees pour $q=1$. Ce travail n'a pas été fait.
- **Extension de l'intervalle.** Elle est possible sans difficulté. Le coût est en $O(q^2/\log q)$ : environ 8 minutes pour $3q$ jusqu'à $q=10^5$.

## Fichiers
`cert/cert3q.cpp` (programme), `cert/run.log` (commandes, résultats, versions, SHA-256), `cert/m2` et `cert/r2` (validation), plus les fichiers de REPORT.md.
