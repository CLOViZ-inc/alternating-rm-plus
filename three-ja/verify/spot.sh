#!/bin/sh
set -eu
test "$#" = 1
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir "$1"
cd "$1"
ulimit -c 0
export TMPDIR="$PWD"
cp "$base"/spot.cpp "$base"/input.hpp .
c++ -std=c++17 -Wall -Wextra -ffp-contract=off -fno-fast-math -O3 spot.cpp -o spot
./spot <"$base/oracle.dat" >spot.log
cat spot.log
