#!/bin/sh
set -eu
test "$#" = 1
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B -c 'import sys;sys.flags.optimize and (print("optimization disables checks",file=sys.stderr),sys.exit(64))'
mkdir "$1"
cp "$base"/src/* "$1/"
cd "$1"
export TMPDIR="$PWD"
ulimit -c 0
python3 -B guards.py >guards.log
cmp guards.log "$base/guards.log"
sh build.sh enclose
./enclose 1000001 >enclose.log
grep -x checked enclose.log
cmp raw.dat "$base/../finite/raw.dat"
sh build.sh actual
./actual <raw.dat >actual.dat 2>actual.log
tail -n 2 "$base/../finite/cubic.dat" >reference
cmp actual.dat reference
echo "verified prefix through state 1000001 and both crossings"
