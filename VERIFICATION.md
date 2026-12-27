# Verifying Tag7

The [2-tag project](results/2-tag/README.md) pins [Lean 4.37.1](results/2-tag/lean-toolchain). Run the root [Makefile](Makefile) or follow the [standalone instructions](results/2-tag/lean/README.md).

| Root command | Coverage |
| --- | --- |
| `make quick` | Three terminating computations and a silent cycle in Python |
| `make check` | Tag7 and its examples in Lean, followed by comparison of the seven rules, four initial queues and their traces in Python and Lean |
| `make replay` | Replay the compiled proofs, examples and shared dependencies with leanchecker after the build |

The Tag7 replay uses two worker threads by default. Run `make replay REPLAY_THREADS=1` to reduce peak memory use.

[Tag7.seven_symbols](results/2-tag/lean/Tag7.lean#L27) gives the upper bound. The exact minimum is open. The [paper-to-proof table](results/2-tag/papers/natural-halting/v1/README.md#from-the-paper-to-lean) lists the formal statements behind the preprint and supplement. Inspect the printed axiom dependencies for `sorryAx`. The binary decidability result used to discuss the lower bound is external.

## Source and adaptations

Nikita Miropolskiy, [*Seven symbols suffice for universal 2-tag evaluation with natural halting*](results/2-tag/papers/natural-halting/v1/Tag7.pdf), 27 December 2026. [CC BY 4.0](results/2-tag/LICENSE) · [Contributions](results/2-tag/papers/natural-halting/v1/research-summary.md).

The [source snapshot](https://github.com/nikat/minimal-universal-computing-system/tree/5ae5ddfb6b7b122b28c94344dd6853a89d17241e) supplies the Tag7 files. The manuscript, supplement and both TeX sources are unchanged. [Collection v1](results/2-tag/papers/natural-halting/v1/README.md) corresponds to [Hexagon v4](https://hexagonmath.org/abs/2612.08563v4) and [aiXiv v2](https://aixiv.online/pdf/2612.11085v2).

The paper cites [the original proof commit](https://github.com/nikat/minimal-universal-computing-system/tree/1eb0ce66c696d3f5f51b13a72a957394ff1ceb58). This collection builds just Tag7 and its examples. It retains the imported compiler modules, extracts the binary difference lemmas and local hypotheses into [Shared](results/2-tag/lean/Shared/), and adjusts imports, namespace references, build targets and documentation. The [main theorem](results/2-tag/lean/Tag7.lean) is unchanged.
