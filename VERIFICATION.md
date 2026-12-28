# Verification

Every paper in this collection proves its main theorem in Lean 4. Each topic under `results/` is its own Lake project with a pinned toolchain, a `VERIFICATION.md` that describes its scope and a `Makefile` with three targets:

| Command | Coverage |
| --- | --- |
| `make quick` | Fast checks without Lean, such as the Python examples |
| `make check` | Lean build of the topic and its comparison checks |
| `make replay` | Kernel replay of the compiled proofs with leanchecker |

Run a target from the collection root to run it in every topic. Python 3.10+ and Make suffice for `make quick`. The other targets need [Lean via elan](https://lean-lang.org/install/) and a C++ compiler.

## What is checked automatically

The [Verify workflow](.github/workflows/verify.yml) runs on every pull request and on `main`. A pull request builds from scratch each topic whose code it changes (changes only under `papers/` do not count), or every topic when the checks themselves change; every merge to `main` rebuilds all topics. The build fails on `sorry`. Each edition's main theorem, named in its `edition.json`, and every `#print axioms` report in the sources may use only `propext`, `Classical.choice` and `Quot.sound`. The full list of checks is in [AGENTS.md](AGENTS.md#checks).

The workflow checks mechanics. Whether a Lean statement says what the paper claims is reviewed by people. Each edition README maps the paper's results to Lean declarations; read it before citing a result.

## Topics

<!-- editions:start -->
| Topic | Scope and provenance |
| --- | --- |
| [Universal 2-tag systems](results/2-tag/README.md) | [results/2-tag/VERIFICATION.md](results/2-tag/VERIFICATION.md) |
| [Dual Coloring](results/dual-coloring/README.md) | [results/dual-coloring/VERIFICATION.md](results/dual-coloring/VERIFICATION.md) |
| [First-order logic](results/first-order-logic/README.md) | [results/first-order-logic/VERIFICATION.md](results/first-order-logic/VERIFICATION.md) |
| [Min-sum subset convolution](results/min-sum-subset-convolution/README.md) | [results/min-sum-subset-convolution/VERIFICATION.md](results/min-sum-subset-convolution/VERIFICATION.md) |
| [PA-independent beepers](results/pa-beepers/README.md) | [results/pa-beepers/VERIFICATION.md](results/pa-beepers/VERIFICATION.md) |
| [Vector subtraction games](results/vector-subtraction/README.md) | [results/vector-subtraction/VERIFICATION.md](results/vector-subtraction/VERIFICATION.md) |
<!-- editions:end -->
