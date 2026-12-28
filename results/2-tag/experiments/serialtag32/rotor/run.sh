#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'from tag import Path,tsv; assert __debug__ and Path("SerialTag32.tsv").read_bytes()==tsv().encode()'
python3 local.py
python3 stripes.py
python3 -c 'from verify import cert;cert()'
python3 translate.py
python3 cert.py
python3 lower.py
python3 uniform.py
python3 -u equivalence.py
python3 stress.py
python3 -u test.py
g++ -O3 -march=native -std=c++17 sweep.cpp -o sweep
g++ -O3 -std=c++17 erase.cpp -o erase
./sweep cases/expand cases/add23 cases/both
sha256sum cases/{expand,add23,both}.{bin,frame} > replay.sha256
./sweep --raw cases/expand --raw cases/add23 --raw cases/both
sha256sum -c replay.sha256
if test -f fingerprints.sha256; then sha256sum -c fingerprints.sha256; fi
python3 readout.py
./erase cases/{expand,add23,both}.frame
python3 reuse.py
