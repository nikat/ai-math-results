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

## SerialTag-32 and live space

The [32 productions](experiments/serialtag32/rotor/SerialTag32.tsv) evaluate a binary two-stack program. The decoder reports the two final stacks exactly once before the queue shrinks to one letter. A divergent computation never reports. For M rows and n input bits, the worst-case initial length is Θ(M log₂(M + 1) + n). During each instruction, the space bound uses the stack lengths at its start, even if the stacks were larger in the past.

[Lean proof guide](lean/SerialTag32/README.md) · [Upper theorem](lean/SerialTag32/CompactTheorem.lean) · [Lower bound](lean/SerialTag32/LowerBound.lean) · [Experiments](experiments/serialtag32/rotor/README.md)

## Bounded XOR clocks

On one to three letters the bounded masks of a fixed table form one of seven spaces, each of size at most eight. The [classifier](lean/ClockSpectra/Total.lean) has no production-length cutoff. A fixed four-letter table realizes infinitely many masks, including the repeating signal 1000 with a shortest word of length 25.

[Proof guide](lean/ClockSpectra/README.md) · [Classification](lean/ClockSpectra/Classification.lean) · [Erasing tables](lean/ClockSpectra/Eraser.lean) · [Four symbols](lean/ClockSpectra/Four.lean)

## Reproduce

Run these commands in `results/2-tag/`. Use Python 3.10+ for the first command and [Lean 4.37.1](lean-toolchain) for the others.

```sh
python3 scripts/check_tag7.py
lake build
python3 scripts/check_tag7.py --lean
make replay
```

[Verification and sources](VERIFICATION.md) · [Tag7 proof revision](https://github.com/nikat/minimal-universal-computing-system/tree/1eb0ce66c696d3f5f51b13a72a957394ff1ceb58) · [Tag7 contribution record](papers/natural-halting/v1/research-summary.md) · [CC BY 4.0](LICENSE)
