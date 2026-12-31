# Reproducing the third edition

## Formal proof

The pinned Lean project uses the standard library. The [guide](../../../lean/ClockSpectra/README.md) identifies the theorem for each part of the proof. From the root of the topic, run

~~~sh
lake build ClockSpectra
LEAN_NUM_THREADS=2 lake env leanchecker --verbose ClockSpectra
~~~

The development includes 346 modules, counting the root file. Two builds followed by kernel replay gave the same results. All 199 reports in the root used only the standard Lean axioms. The [comparison](Comparison.md) tracks 103 earlier declaration types, including all 34 declarations in the previous edition's inventory. It separates changes in the proofs of the original theorems from the added statements.

## Computations

The [edition guide](README.md) lists prerequisites and individual checks. From this directory run

~~~sh
python3 -B reproduce.py
python3 -B reproduce.py --all
python3 -B compare_edition.py
~~~

The first two commands can also be run from the extracted archive. The third needs a built project and the previous edition. The optional checks include the original residue calculation, tests of the maximal classes and the trace witnesses. The Python routines and the Lean definitions are independent. Comparisons on finite test sets do not prove that the implementations agree on all inputs.

## Printed proofs

Run `python3 -B validate_edition.py --rebuild` with the tools specified in [README.md](README.md). The check extracts the article attachment, compares every entry against its source and verifies its digest. It checks the destinations in the companion and rebuilds both PDFs. Byte identity requires the same versions of TeX, Pandoc and the fonts. The ZIP digest identifies the proof notes, scripts and reference outputs. The Git revision linked in the article identifies the Lean sources.
