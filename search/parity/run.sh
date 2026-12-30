#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
"${CXX:-c++}" -std=c++20 -O3 "$here/all.cpp" -o trial
sample() {
    ./trial "$1" "$2" "$3" 731 > "a$1"
    tail -1 "a$1"
}
sample 4   100000 99
sample 5  1000000 93
sample 6  1000000 87
sample 7  1000000 77
sample 8  1000000 65
sample 9  1000000 55
sample 10  600000 49
sample 11  400000 43
sample 12  400000 37
python3 "$here/check.py"
