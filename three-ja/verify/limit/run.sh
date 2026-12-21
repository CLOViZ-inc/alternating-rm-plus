#!/bin/sh
set -eu
test "$#" = 1
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B -c 'import sys;sys.flags.optimize and (print("optimization disables checks",file=sys.stderr),sys.exit(64))'
mkdir "$1"
for f in exit.cpp exit.py interval.hpp base.hpp build.sh chart.txt; do cp "$base/$f" "$1/";done
cd "$1"
ulimit -c 0
export TMPDIR="$PWD"
sh build.sh exit
python3 -B exit.py
