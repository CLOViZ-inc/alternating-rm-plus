#!/bin/sh
set -eu
test "$#" = 1
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B -c 'import sys;sys.flags.optimize and (print("optimization disables checks",file=sys.stderr),sys.exit(64))'
mkdir "$1"
cd "$1"
ulimit -c 0
export LC_ALL=C TMPDIR="$PWD"
sh "$base/prefix/run.sh" prefix
for f in enclose.log actual.log; do cmp "prefix/$f" "$base/prefix/$f";done
sh "$base/finite/run.sh" finite
cmp finite/chart.txt "$base/chart.txt"
sh "$base/run.sh" tail
python3 -B "$base/gaps.py" >gaps.log
cmp gaps.log "$base/gaps.log"
python3 -B "$base/diagnostic.py" diagnostic >diagnostic.log
cmp diagnostic.log "$base/diagnostic.log"
echo "PASS numerical certificates: zero start, finite transport and shrinking region; see note.md for the analytic implications."
