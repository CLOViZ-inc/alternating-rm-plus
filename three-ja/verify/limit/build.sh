#!/bin/sh
set -eu
${CXX:-c++} -std=c++17 -Wall -Wextra -O2 -isystem ${GMP_PREFIX:-/opt/homebrew}/include "$1.cpp" -L${GMP_PREFIX:-/opt/homebrew}/lib -lgmpxx -lgmp -o "$1"
