# PA-independent beepers

[Papers](papers/README.md) · [Paper and proof map](papers/guard/README.md) · [PDF](papers/guard/v1/main.pdf) · [TeX](papers/guard/v1/main.tex) · [Lean certificate](lean/Guard/Results.lean)

Both machines start in state 22 on one blank two-way infinite binary tape. The same move indices carry the two signals. For each program, Lean proves the truth of a specific closed formula of first-order arithmetic and rules out PA derivations of both the formula and its negation.

| Program | States | Signal on move t |
| --- | ---: | --- |
| [Guard25](lean/Guard25.tm) | 25 | State 22 reads 0 before the move |
| [Guard26](lean/Guard26.tm) | 26 | The move enters state 25 |

The bounds improve the Stair26 pair in [Mira Cult's development at 85b6380](https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/pa-independent-beepers) by one state each. Mira Cult’s [Stair-36](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/pa-independent-beepers/extensions/stair36/PROOF.md) already uses unrestricted digits and a linear restart on a five-symbol tape. Guard25 implements its positive update with two tape symbols. A movable 01 pair ends a leftward scan. One sweep repairs an arbitrary gap between the compared digits. Restart maps a nonempty all-zero word of length z to the singleton [z+2] in 12z+42 moves. Both minimum state counts remain open.

## Verification

Run these commands in this directory. The pinned Lean 4.33.1 project uses the standard library and the sources included here.

```sh
lake build Guard
lake env lean lean/Audit.lean
lake env leanchecker --fresh -v Guard
python3 scripts/quotient.py lean/Guard25.tm lean/Guard26.tm
python3 scripts/check_edition.py
```

The first three commands build the proof, report the assumptions and replay the kernel checks. `Guard.certificate` uses only `propext`, `Classical.choice` and `Quot.sound`. Both row quotient proofs use no axioms. The Python checks compare the printed programs with the literal inputs, resolve the edition's Lean names and test the finite row refinement. For the §10 comparison, add `--stair PATH` to the last command, using the cited upstream `machines/M26/machine.tm` as PATH. Use Python 3.10 or newer. To rebuild the manuscript, run `tectonic papers/guard/v1/main.tex`.

The [verification guide](VERIFICATION.md) also covers the exhaustive dispatch test on all 262,143 nonempty words of weight at most 18. Run `python3 scripts/dispatch.py` to reproduce §6.

## How far can direct merging go?

[Quotient.lean](lean/Guard/Quotient.lean) shows that no two rows can be identified by a fixed state map preserving writes, directions and successor classes on both bits. The 25-state check ignores the mark. The 26-state check distinguishes the beep state. Removing that observation allows the projection back to Guard25.

The [finite check](scripts/quotient.py) also follows 13,592 moves from blank. It visits all 50 arms of Guard25 and 51 of the 52 arms of Guard26. The missing arm is state 25 reading 1. Absence in this prefix alone gives no unreachability proof.

A broader [experiment](scripts/orbit.cpp) merges any pair of Guard25 states, redirects all incoming edges and chooses both arms of the merged row freely. All other arms retain their writes and moves. Each new arm has 96 choices, giving 300 × 96² = 2,764,800 candidates. Run it separately with a C++17 compiler.

```sh
mkdir -p .lake/build/bin
c++ -O3 -std=c++17 scripts/orbit.cpp -o .lake/build/bin/orbit
.lake/build/bin/orbit lean/Guard25.tm
```

Each candidate must reproduce the first 31 successive tape, head and projected state boundaries of the original blank run. The first segment is the 12-move boot to [0]. At each segment the candidate may take any positive number of moves up to 64(s+1)², where s is the input size in pairs counted by the word weight, or zero at boot. Signals are ignored. The baseline takes 16,638 moves. After 30 segments 58 candidates remain. After 31 none remain. The result depends on the boundary encoding, time limit and local edit model. It supplies no general lower bound.

## Provenance

The 19 modules in [BeeperPA](lean/BeeperPA/) are unchanged upstream sources. The [Guard modules](lean/Guard/) adapt parts of the Stair26 simulation. The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). New code and scripts use [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The [MIT notice](Mira-Cult-MIT.txt) covers the upstream modules and borrowed portions. See the [contribution record](papers/guard/v1/research-summary.md) for the scope of reuse and the new proofs.
