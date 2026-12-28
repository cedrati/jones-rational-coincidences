# Contexte commun (28 dec. 2026) - denominateurs composes des q-rationnels
Published: https://github.com/cedrati/jones-rational-coincidences ; local clone READ ONLY: /home/claude/jones
Read denominators/README.md (Theorem: S_{a/s}=S_{b/s} => s | (a-b)(ab+1)), twins/THEOREM.md (note A, Jones, rho, J) and twins/CONJECTURE.md (note B: brick (x,x^tau), join, flip).
Trivial equalities: a=b, ab=-1 mod s. S_{-a/s} and S_{a^{-1}/s} = reversed S_{a/s}. "Nontrivial" = neither.
Data here: census.cpp (./census A B > file ; stderr = counts), eq12000.txt: each line "s a1 a2 .." = one class of nontrivially equal S, one representative per {a,-1/a}. Exact hash at 2 points mod 2^61-1.
S = lower-left entry of prod M(c), M(c)=([c]_q,-q^(c-1);1,0); M'(1): 2M'=kM+MZ-ZM, Z=(1,-1;1,0).
Link to rho of note A: J = -delta a'  (diagonal entry) ; in the triangular model S->(0,-1;1,0), T->(u,1;0,1/u), S(u^2) = lower-left C, J = C-(u-1/u)D.
Rules: exact computation; say what is PROVED / COMPUTED / CONJECTURED; keep negative results; never claim novelty. Never write in /home/claude/jones or push or publish anywhere. 2 CPU cores shared by 3 agents: one process at a time, foreground runs < 9 min, hot loops in C/C++. Work only in your own subfolder.
