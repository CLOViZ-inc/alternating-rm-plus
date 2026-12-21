#!/bin/sh
# Run from the directory with the source files. Never overwrites the reference CSV.
set -eu
out=${1:-run}
python3 -B -c 'import sys; sys.flags.optimize and sys.exit("Python optimization disables checks")'
mkdir "$out"
cc -std=c11 -Wall -Wextra -O2 -fno-fast-math verify.c -lm -o "$out/verify"
"$out/verify" 10000000 > "$out/trajectories.csv"
python3 independent.py "$out/trajectories.csv"
python3 stress.py
for n in 2000 20000 200000 2000000; do
    "$out/verify" "$n" .4 .4 | tail -1
done > "$out/witness.csv"
python3 - "$out/witness.csv" <<'PY'
import sys,csv,math
with open(sys.argv[1]) as f:
    v=[float(row[5])/int(row[2]) for row in csv.reader(f)]
print('witness exponents:',[math.log10(y/x) for x,y in zip(v,v[1:])])
PY
python3 check_shift.py
python3 global_test.py
python3 clip_test.py
cc -std=c11 -Wall -Wextra -O2 -fno-fast-math three.c -lm -o "$out/three"
"$out/three" > "$out/three.csv"
grep ',10000000,' "$out/three.csv"
python3 group_check.py
