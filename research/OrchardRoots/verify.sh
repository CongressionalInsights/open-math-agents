#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
project=${FC_ROOT:-"$src/../../.oma/formal-conjectures"}
if [[ ! -f "$project/.lake/build/lib/lean/FormalConjectures/ErdosProblems/101.olean" || ! -f "$project/.lake/build/lib/lean/FormalConjectures/GreensOpenProblems/69.olean" ]]; then
  printf '%s\n' "Set FC_ROOT to an absolute path to formal-conjectures with Erdős 101 and Green 69 built." >&2
  exit 2
fi
bin=${LEAN_BIN:-$(cd "$project" && lean --print-prefix)/bin}
export PATH="$bin:$PATH"
libs=("$project"/.lake/build/lib/lean "$project"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$PWD:$(IFS=:; echo "${libs[*]}")"
lean --version
python3 "$src/prepare.py"
check_module() {
  local name=$1
  shift
  if ! lean -j2 "$@" -o "$name.olean" "$name.lean" >"$name.build.log" 2>&1; then
    cat "$name.build.log"
    return 1
  fi
  cat "$name.build.log"
  if grep -Eq 'sorryAx|uses .sorry.|admit|nativeDecide|implementedBy' "$name.build.log"; then
    return 1
  fi
  leanchecker -v "${name//\//.}"
}
check_green() {
  check_module OMAReductions/R_Green69_green_69_R1
  check_module CaseTwo
  check_module OMAReductions/R_Green69_green_69_R5
  check_module Tripartite
  check_module Moments
}
check_erdos() {
  check_module OMAReductions/R_Erdos101_erdos_101_R1
  check_module OMAReductions/R_Erdos101_erdos_101_R1_H1_R1
  check_module ExternalSecants
  check_module AllFour
}
cp "$src"/{Roots,RootTransfer,Both,FourCells,FewSecants,TwoMarks,Positions,IntervalCount,Polar,ConvexReduction,Triples,Pattern,Frame,Moments3,Ordered,CutBudget,AnchorBudget,Green,Cube,Transfer,Family,High,Joint}.lean .
check_green &
pid=$!
check_erdos
wait "$pid"
check_module RootTransfer -DwarningAsError=true
check_module Roots -DwarningAsError=true
check_module Both -DwarningAsError=true
check_module FourCells -DwarningAsError=true
check_module FewSecants -DwarningAsError=true
check_module TwoMarks -DwarningAsError=true
check_module Positions -DwarningAsError=true
check_module IntervalCount -DwarningAsError=true
check_module Polar -DwarningAsError=true
check_module ConvexReduction -DwarningAsError=true
check_module Triples -DwarningAsError=true
check_module Pattern -DwarningAsError=true
check_module Frame -DwarningAsError=true
check_module Moments3 -DwarningAsError=true
check_module Ordered -DwarningAsError=true
check_module CutBudget -DwarningAsError=true
check_module AnchorBudget -DwarningAsError=true
for mod in Green Cube Transfer Family High Joint; do
  check_module "$mod" -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true
done
printf 'Verified 9 upstream modules and 23 local modules. The original questions remain open in these files.\n'
