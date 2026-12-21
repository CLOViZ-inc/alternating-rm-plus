#!/bin/sh
set -eu
test "$#" = 1
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B -c 'import sys;sys.flags.optimize and (print("optimization disables checks",file=sys.stderr),sys.exit(64))'
mkdir "$1"
cp "$base"/*.hpp "$base"/*.cpp "$base"/chart.txt "$base"/bounds.py "$1/"
cd "$1"
export TMPDIR="$PWD" LC_ALL=C
ulimit -c 0
cmp chart.txt "$base/finite/chart.txt"
python3 -B bounds.py >bounds.log
cmp bounds.log "$base/bounds.log"
c++ -std=c++17 -Wall -Wextra -ffp-contract=off -fno-fast-math -O3 proof.cpp -o oracle
./oracle >oracle.log
cmp oracle.dat "$base/oracle.dat"
cmp oracle.log "$base/oracle.log"
c++ -std=c++17 -Wall -Wextra -ffp-contract=off -fno-fast-math -O3 tube.cpp -o tube
./tube <oracle.dat >tube.log
cmp tube.log "$base/tube.log"
echo "PASS tail only: 50 slabs, 462 terms, 56 chart rows, entry, 4 sides, transverse energy, positive steps down to 0"
