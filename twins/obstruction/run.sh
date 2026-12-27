#!/bin/sh
# Reproduces results.txt and groups_not_connected.txt, and FAILS (non-zero exit) if any check fails. About 2 minutes.
set -eu
cp ../../census/coincidences.txt.gz ../constructions.txt.gz ../homcheck_first.py .
g++ -O3 -std=c++17 obstruction.cpp -o obstruction
python3 pairs.py coincidences.txt.gz > pairs.txt
./obstruction < pairs.txt > results.new
cmp results.new results.txt; [ "$(wc -l < results.new)" -eq 32793 ]
echo "results.txt reproduced, 32793 lines"
python3 groups.py results.new coincidences.txt.gz constructions.txt.gz
# reference_groups.txt comes from the first version of the program, which always tested both orientations
sort groups_not_connected.txt > g1; sort reference_groups.txt > g2; cmp g1 g2; [ "$(wc -l < g1)" -eq 928 ]; rm g1 g2
echo "the 928 groups agree with the reference file"
python3 random_moves.py 40000 20000 > moves.txt
./obstruction < moves.txt > moves.out
[ "$(wc -l < moves.out)" -eq 40000 ]
if grep -q 'DIFF.*DIFF' moves.out; then echo "ERROR: a true move is blocked"; grep 'DIFF.*DIFF' moves.out | head; exit 1; fi
if grep -Eq 'ERR|NOT|big' moves.out results.new; then echo "ERROR in the program output"; exit 1; fi
echo "40000 true moves tested, none blocked"
python3 cross.py
python3 weights.py results.txt 5000
echo "ALL CHECKS PASSED"
