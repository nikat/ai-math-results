# Verifying the 2-tag systems

This topic pins [Lean 4.37.1](lean-toolchain) and uses only the Lean standard library. Run these targets from `results/2-tag/`, or from the collection root to run them in every topic. See the guides for [Tag7](lean/README.md) and [SerialTag-32](lean/SerialTag32/README.md).

| Command | Coverage |
| --- | --- |
| `make quick` | Tag7 only, three terminating computations and a silent cycle in Python |
| `make check` | ClockSpectra, SerialTag-32, Tag7 and its examples in Lean, followed by comparison of the seven rules, four initial queues and their traces in Python and Lean |
| `make replay` | Replay the compiled proofs, examples and shared dependencies with leanchecker after the build |

The replay uses two worker threads by default. Run `make replay REPLAY_THREADS=1` to reduce peak memory use.

[Tag7.seven_symbols](lean/Tag7.lean#L27) gives the upper bound. The exact minimum is open. The [paper-to-proof table](papers/natural-halting/v1/README.md#from-the-paper-to-lean) lists the formal statements behind the preprint and supplement. The binary decidability result used to discuss the lower bound is external.

## Tag7 source and adaptations

Nikita Miropolskiy, [*Seven symbols suffice for universal 2-tag evaluation with natural halting*](papers/natural-halting/v1/Tag7.pdf), 27 December 2026. [CC BY 4.0](LICENSE) · [Contributions](papers/natural-halting/v1/research-summary.md).

The [source snapshot](https://github.com/nikat/minimal-universal-computing-system/tree/5ae5ddfb6b7b122b28c94344dd6853a89d17241e) supplies the Tag7 files. The manuscript, supplement and both TeX sources are unchanged. [Collection v1](papers/natural-halting/v1/README.md) corresponds to [Hexagon v4](https://hexagonmath.org/abs/2612.08563v4) and [aiXiv v2](https://aixiv.online/pdf/2612.11085v2).

The paper cites [the original proof commit](https://github.com/nikat/minimal-universal-computing-system/tree/1eb0ce66c696d3f5f51b13a72a957394ff1ceb58). The Tag7 build covers the theorem and its examples. It retains the imported compiler modules, extracts the binary difference lemmas and local hypotheses into [Shared](lean/Shared/), and adjusts imports, namespace references, build targets and documentation. The [main theorem](lean/Tag7.lean) is unchanged.

## SerialTag-32

The [proof guide](lean/SerialTag32/README.md) describes the formalization of Nikita Miropolskiy's construction. Run `lake build SerialTag32` and then `LEAN_NUM_THREADS=2 lake env leanchecker --verbose SerialTag32` for this library alone. The [upper theorem](lean/SerialTag32/CompactTheorem.lean) uses one encoder for correctness, initial size and live space. The [counting theorem](lean/SerialTag32/LowerBound.lean) allows an arbitrary joint encoder and any functional exact-output relation. The [audit](lean/SerialTag32/CompactAudit.lean) specializes the lower bound and checks the transcribed production table.

The [experimental compilers](experiments/serialtag32/rotor/README.md) use different instruction schedules from Lean. The finite examples and their numerical sizes are separate reproducibility checks. Run `bash experiments/serialtag32/rotor/run.sh` for those tests with Python 3.10+, Bash, GNU sha256sum and a C++17 compiler. The script generates large sample files locally.

## ClockSpectra

Nikita Miropolskiy, *The four-symbol threshold for bounded XOR clocks in 2-tag systems*. The [formalization](lean/ClockSpectra/README.md) proves the spectrum classification, total recognition, sharp length bound with erasure and the exact four-letter theorem. The [root module](lean/ClockSpectra.lean) reports axiom dependencies. Use `lake build ClockSpectra` for this development alone. The Makefile replays it separately to limit peak memory.

The model uses the [sweep convention and clock table of Lancelot de Ferrière](https://github.com/wraitii/tag-systems/blob/036871664d88f11c25dac57dd04065dcdbe771f2/paper/six-symbol-tag.tex). The formal proofs use the Lean standard library. They require no trust in separate Python or C++ calculations and make no claim of program equivalence.
