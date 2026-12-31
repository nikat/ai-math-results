# Online traveling repairpersons

A deterministic phase algorithm for weighted online routing achieves a competitive ratio of **3.3768656** on any metric with a common depot and any positive number of servers. It fixes the route before departure, then chooses a return deadline after observing more requests.

A simpler score and a single quadratic density on the last interval improve the factor from 3.376866. The [first edition](papers/phase-cutoffs/v1/README.md) and its eight-slope proof remain available.

The [main theorem](lean/OnlineTRP.lean) includes causality, return feasibility, finite completion and comparison with every feasible offline appointment schedule. The [verification guide](VERIFICATION.md) explains the model, the proof modules and the numerical witnesses.

Run these commands from this directory with Lean 4.37.1, Lake, Python 3.11 or later and Make.

```sh
lake exe cache get
make check
make replay
```

For the independent rational bounds alone, run `make quick`. Run `make compare` to check both the new bounds and the original table in v1. The optional `make audit` checks an export of the two main proofs with the Lean kernel and Lean4Lean.

OpenAI ChatGPT and Codex did most of the research work, including the phase rule, the credit argument, the search for constants, the Lean formalization and the manuscript, under the direction of Nikita Miropolskiy.

The proof and scripts are under the [Apache License 2.0](LICENSE). The paper is licensed under CC BY 4.0.
