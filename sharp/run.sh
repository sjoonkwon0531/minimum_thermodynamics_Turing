#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python -B slope.py
python -B threshold.py
python -B sharp.py
for stem in outer base extension;do
  g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all "$stem.cpp" -o "$tmp/test"
  "$tmp/test"
done
