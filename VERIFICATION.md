# Verification

[MSSC v1](results/min-sum-subset-convolution/VERIFICATION.md) has a partial formalization. Lean proves that an efficient record producer would imply Claim 1.1. The existence of such a producer remains open in Lean. The other papers have Lean 4 proofs of their main theorems.

Each topic under `results/` is its own Lake project with a pinned toolchain, a `VERIFICATION.md` that describes its scope and a `Makefile` with three targets:

| Command | Coverage |
| --- | --- |
| `make quick` | Fast checks without Lean, such as the Python examples |
| `make check` | Lean build of the topic and its comparison checks |
| `make replay` | Kernel replay of the compiled proofs with leanchecker |

Run a target from the collection root to run it in every topic. Python 3.10+ and Make suffice for `make quick`. The other targets need [Lean via elan](https://lean-lang.org/install/) and a C++ compiler.

## What is checked automatically

The [Verify workflow](.github/workflows/verify.yml) runs on every pull request and on `main`. A pull request builds from scratch each topic whose code it changes or whose editions change what they claim about Lean (other changes under `papers/` do not count), or every topic when the checks themselves change; every merge to `main` rebuilds all topics. The build fails on `sorry`. The theorem named in each `edition.json`, and every `#print axioms` report in the sources may use only `propext`, `Classical.choice` and `Quot.sound`. The full list of checks is in [AGENTS.md](AGENTS.md#checks).

The workflow checks mechanics. Whether a Lean statement says what the paper claims is reviewed by people. Each edition README maps the paper's results to Lean declarations; read it before citing a result.

## Topics

<!-- editions:start -->
| Topic | Scope and provenance |
| --- | --- |
| [Universal 2-tag systems](results/2-tag/README.md) | [results/2-tag/VERIFICATION.md](results/2-tag/VERIFICATION.md) |
| [Binary heaps](results/binary-heaps/README.md) | [results/binary-heaps/VERIFICATION.md](results/binary-heaps/VERIFICATION.md) |
| [Dual Coloring](results/dual-coloring/README.md) | [results/dual-coloring/VERIFICATION.md](results/dual-coloring/VERIFICATION.md) |
| [First-order logic](results/first-order-logic/README.md) | [results/first-order-logic/VERIFICATION.md](results/first-order-logic/VERIFICATION.md) |
| [Min-sum subset convolution](results/min-sum-subset-convolution/README.md) | [results/min-sum-subset-convolution/VERIFICATION.md](results/min-sum-subset-convolution/VERIFICATION.md) |
| [Online traveling repairpersons](results/online-trp/README.md) | [results/online-trp/VERIFICATION.md](results/online-trp/VERIFICATION.md) |
| [PA-independent beepers](results/pa-beepers/README.md) | [results/pa-beepers/VERIFICATION.md](results/pa-beepers/VERIFICATION.md) |
| [Submodular minimization](results/submodular-minimization/README.md) | [results/submodular-minimization/VERIFICATION.md](results/submodular-minimization/VERIFICATION.md) |
| [Vector subtraction games](results/vector-subtraction/README.md) | [results/vector-subtraction/VERIFICATION.md](results/vector-subtraction/VERIFICATION.md) |
<!-- editions:end -->
