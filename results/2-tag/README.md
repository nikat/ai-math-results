# Universal 2-tag systems

[Publications](papers/README.md) · [Lean proofs](lean/README.md) · [Run the examples](experiments/tag7/README.md)

## Seven symbols suffice

A fixed table evaluates every partial recursive function of finite arity. The table and decoder never change. The program selects a template, and substituting its inputs produces the initial queue.

[Tag7 · collection v1](papers/natural-halting/v1/README.md) · [PDF](papers/natural-halting/v1/Tag7.pdf) · [TeX](papers/natural-halting/v1/main.tex) · [Checkpoints](papers/natural-halting/v1/Checkpoints.pdf) · [Main theorem](lean/Tag7.lean#L27)

Each step removes the first two letters and appends the production of the first. A queue of length zero or one halts. For example, `aDeG` becomes `eGb`, then `b`.

| First letter | `D` | `d` | `G` | `a` | `b` | `z` | `e` |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Append | `dzz` | `zG` | `zzDDDDzzDDDeDe` | `b` | `eaeaeaeaaz` | `e` | empty |

The [decoder](lean/Tag7/Statement.lean#L88) reads the current queue. On a defined input exactly one step reports the value, and the computation later halts at `b`. An undefined input runs forever in silence. The exact minimum number of letters is open.

## Reproduce

Run these commands in `results/2-tag/`. Use Python 3.10+ for the first command and [Lean 4.37.1](lean-toolchain) for the others.

```sh
python3 scripts/check_tag7.py
lake build
python3 scripts/check_tag7.py --lean
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Tag7 Examples Shared Tag9
```

[Verification and sources](VERIFICATION.md) · [Original proof revision](https://github.com/nikat/minimal-universal-computing-system/tree/1eb0ce66c696d3f5f51b13a72a957394ff1ceb58) · [Contribution record](papers/natural-halting/v1/research-summary.md) · [CC BY 4.0](LICENSE)
