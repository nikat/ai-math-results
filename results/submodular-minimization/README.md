# Submodular minimization

Given an inclusion-maximal chain of minimizers with **k strict steps**, how many additional exact value queries recover **all** minimizers?

The sharp leading term is **k²/4**. A deterministic adaptive algorithm attains it on every admissible real-valued submodular function. For every fixed chain, even a randomized algorithm with a fixed positive chance of finishing correctly within its query budget needs the same leading term. For worst-input expected cost and per-input success probability at least s, the sharp leading term is **sk²/4**.

The chain is part of the input. Finding a chain or a single minimizer from an arbitrary oracle is a separate problem. Computation between queries is unrestricted.

The [main theorem](lean/ChainRecovery.lean) and the [verification guide](VERIFICATION.md) give the precise statements, the proof map and reproduction instructions.

```sh
lake exe cache get
make check
make replay
```

Use Lean 4.37.1, Lake, Make and Python 3.11 or later. The cache command is optional. The small example checks also run separately with `make quick`. To export the proofs and recheck them with two kernels, run `make audit`.

OpenAI ChatGPT and Codex did most of the research work under the direction of Nikita Miropolskiy, including the algorithm, lower bounds, Lean proofs, test programs and manuscript.

The code is under the [Apache License 2.0](LICENSE). The manuscript is licensed under CC BY 4.0.
