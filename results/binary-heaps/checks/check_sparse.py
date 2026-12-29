#!/usr/bin/env python3
"""Run from the Lean project root on Linux with the pinned Lean toolchain.

    lake build HeapBounds.Mass
    lake env python3 checks/check_sparse.py

This is a numerical regression test of the very function in Sparse.run_sum.
It does not prove a proposition or feed computed values back into the kernel.
The Lean wrapper performs the complete computation of the reported quantities.
Python reads the expected integers from HeapBounds/Truncation.lean.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess
import tempfile

LEAN = r'''
import HeapBounds.Mass
open HeapBounds.Truncation.Routing.Sparse

@[export check_sparse_main]
def checkSparseMain (k digits : Nat) : IO Unit := do
  let rows := sparseRun k digits
  let retained := (rows.map Prod.snd).sum
  let deficit := 2^112 - retained
  unless massTest k digits deficit do throw (IO.userError "Inconsistent routing mass")
  IO.println s!"{k} {digits} {rows.length} {retained} {deficit}"
'''

# Only the reachable Lean code is linked. Lean 4.37 uses static or lazy
# initialization for the constants used by this pure evaluator.
DRIVER = r'''
#include <lean/lean.h>
extern int atoi(const char *);
extern void lean_initialize(void);
extern lean_object *initialize_Init(uint8_t builtin);
extern lean_object *check_sparse_main(lean_object *, lean_object *);

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    lean_initialize();
    lean_object *res = initialize_Init(1);
    if (lean_io_result_is_error(res)) return 3;
    lean_dec(res);
    lean_io_mark_end_initialization();
    res = check_sparse_main(lean_box(atoi(argv[1])), lean_box(atoi(argv[2])));
    if (lean_io_result_is_error(res)) {
        lean_io_result_show_error(res);
        lean_dec(res);
        return 4;
    }
    lean_dec(res);
    return 0;
}
'''

CASES = [("massR", 5, 14), ("mass5", 5, 13), ("mass6", 6, 13),
         ("mass7", 7, 13), ("mass8", 8, 13)]


def compile_test(tmp):
    source = tmp / "Replay.lean"
    wrapper = tmp / "Replay.c"
    driver = tmp / "driver.c"
    exe = tmp / "replay"
    source.write_text(LEAN)
    driver.write_text(DRIVER)
    # Sparse.c and Raw.c are unmodified outputs of the same build as the
    # imported proof. The other two files provide compiler specializations.
    sources = [
        ".lake/build/ir/HeapBounds/Mass.c",
        ".lake/build/ir/HeapBounds/Sparse.c",
        ".lake/build/ir/HeapBounds/Raw.c",
        ".lake/packages/batteries/.lake/build/ir/Batteries/Linter/Frontend.c",
        ".lake/packages/plausible/.lake/build/ir/Plausible/Gen.c",
    ]
    env = {**os.environ, "TMPDIR": str(tmp)}
    subprocess.run(["lean", "-R", tmp, "-c", wrapper, source], env=env, check=True)
    subprocess.run(["leanc", "-O3", *sources, wrapper, driver, "-o", exe],
                   env=env, check=True)
    return exe


def main():
    text = Path("HeapBounds/Truncation.lean").read_text()
    expected = dict(re.findall(r"^def (mass[R5678]) : ℝ := ([0-9]+)$", text, re.M))

    counts = [270, 211, 172, 142, 124]

    def run(case):
        name, k, digits = case
        result = subprocess.check_output([exe, str(k), str(digits)], text=True)
        k1, d1, count, retained, deficit = map(int, result.split())
        if (k1, d1) != (k, digits) or retained + deficit != 2**112:
            raise ValueError(f"invalid evaluator output for {name}: {result}")
        if count != counts[CASES.index(case)] or deficit != int(expected[name]):
            raise ValueError(f"{name}: computed {deficit}, expected {expected[name]}")
        return f"{name} {k} {digits} {count} {retained} {deficit} OK"

    with tempfile.TemporaryDirectory() as tmp:
        exe = compile_test(Path(tmp).resolve())
        print("name k digits rows retained deficit status", flush=True)
        with ThreadPoolExecutor(max_workers=5) as workers:
            for line in workers.map(run, CASES):
                print(line, flush=True)


if __name__ == "__main__":
    main()
