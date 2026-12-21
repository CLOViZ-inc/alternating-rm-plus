#!/bin/sh
# Run from this distribution, specifying a new working directory.
set -eu
test "$#" = 1
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
python3 -B -c 'import sys;sys.flags.optimize and (print("optimization disables checks",file=sys.stderr),sys.exit(64))'
mkdir "$1"
cd "$1"
export TMPDIR="$PWD" OMP_NUM_THREADS=1 LC_ALL=C
ulimit -c 0
v="$base/verify"
(cd "$base" && shasum -a 256 -c SHA256SUMS) >hashes.log
sh "$v/all.sh" result >all.log
cmp all.log "$v/all.log"
python3 -B "$v/test.py" mutations result >test.log
cmp test.log "$v/test.log"
python3 -B "$v/finite/test.py" finite-tests >finite.log
cmp finite.log "$v/finite/test.log"
sh "$v/limit/run.sh" limit >limit.log
cmp limit.log "$v/limit/result.log"
python3 -B "$v/limit/test.py" limit >limit-tests.log
cmp limit-tests.log "$v/limit/test.log"
sh "$v/spot.sh" spot >spot.log
cmp spot.log "$v/spot.log"
printf '%s\n' 'PASS numerical checks and controls (61 + 15 + 5), including the independent point calculation.'
