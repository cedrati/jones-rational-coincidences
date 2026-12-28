source /tmp/leanmod3/env.sh
export LEAN_PATH=$(echo $LEAN_PATH | sed 's#:/tmp/ol##'):research/3-exact-slope/lean/ol
cd research/3-exact-slope/lean
timeout 520 lean -M 5500 -o ol/$1.olean $1.lean
