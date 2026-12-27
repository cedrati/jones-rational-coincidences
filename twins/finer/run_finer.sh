#!/bin/sh
# FAILS (non-zero exit) if any check fails. About 6 minutes. Needs g++, python3, numpy.
set -eu
cp ../../census/coincidences.txt.gz ../constructions.txt.gz ../homcheck_first.py ../obstruction/random_moves.py .
cp ../obstruction/results.txt results_first_test.txt
g++ -O3 -std=c++17 finer.cpp -o finer
echo "== regular point l = 17, u0 = 3"
cut -d'|' -f1 new37_results.txt > in37.txt
./finer 30000000 17 < in37.txt > out37.txt; cmp out37.txt new37_results.txt; echo "the 37 new pairs are blocked"
python3 regular_groups.py results_first_test.txt new37_results.txt coincidences.txt.gz finer_groups_not_connected.txt
echo "== first point l = 13, u0 = 2 (degenerate, valid by the new proof): pairs below 5000 and true moves"
awk -F'[ |]+' '$1<5000{print $1,$2,$3}' finer_results.txt > in.txt; awk -F'[ |]+' '$1<5000' finer_results.txt > ref.txt
DEGENERATE=1 ./finer 60000000 13 < in.txt > new.txt; cmp new.txt ref.txt; echo "$(wc -l < new.txt) lines reproduced"
python3 finer_groups.py finer_results.txt coincidences.txt.gz constructions.txt.gz
python3 random_moves.py 40000 20000 > moves.txt; DEGENERATE=1 ./finer 60000000 13 < moves.txt > moves.out
[ "$(wc -l < moves.out)" -eq 40000 ]
if grep -Eq 'ERR|big' moves.out new.txt out37.txt; then echo "ERROR in the program output"; exit 1; fi
if grep -Evq 'same|-$' moves.out; then echo "ERROR: a true move is blocked"; exit 1; fi
echo "40000 true moves tested, none blocked"
python3 finer_check.py finer_results.txt > fcheck.txt; tail -1 fcheck.txt
python3 notorsion.py > notorsion.new; [ "$(grep -c OK notorsion.new)" -eq 19 ]; echo "no torsion in 19 groups"
echo "Not run here: python3 check37.py new37_results.txt constructions.txt.gz  (second program at the regular point, about 12 minutes)"
echo "ALL CHECKS PASSED"
