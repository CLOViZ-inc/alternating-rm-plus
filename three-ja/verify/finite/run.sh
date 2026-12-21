#!/bin/sh
set -eu
test "$#" = 1
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B -c 'import sys;sys.flags.optimize and (print("optimization disables checks",file=sys.stderr),sys.exit(64))'
mkdir "$1"
cp "$base"/*.hpp "$base"/proof.cpp "$base"/*.py "$base"/*.dat "$1/"
cd "$1"
export TMPDIR="$PWD"
ulimit -c 0
python3 -B entry.py >entry.log
python3 -B constants.py >constants.log
c++ -std=c++17 -Wall -Wextra -ffp-contract=off -fno-fast-math -O3 proof.cpp -o proof
./proof >result.log
for f in entry.log constants.log chart.txt result.log; do cmp "$f" "$base/$f"; done
echo "PASS finite capture and gaps only"
