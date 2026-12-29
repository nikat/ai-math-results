# Lean proofs for 2-tag systems

[ClockSpectra](ClockSpectra/README.md) gives the bounded XOR clock classification and threshold. [SerialTag-32](SerialTag32/README.md) proves the two-stack simulation and space bounds. Run `make check` and `make replay` in the topic directory for all developments.

## Verifying the seven-symbol construction

The main statement is [`Tag7.seven_symbols`](Tag7.lean#L27). Read the [definitions](Tag7/Statement.lean), [proof guide](Tag7/README.md) and [table of correspondences](../papers/natural-halting/v1/README.md#from-the-paper-to-lean) alongside the manuscript.

Run these commands in `results/2-tag/` with the [pinned Lean release](../lean-toolchain).

```sh
lake build
LEAN_NUM_THREADS=2 lake env leanchecker --verbose Tag7 Examples Shared Tag9
python3 scripts/check_tag7.py --lean
```

Inspect the `#print axioms` output in [Tag7.lean](Tag7.lean). The theorem gives an upper bound. Optimality is open.

### Tag7 code layout

- [Tag7](Tag7/) contains the table, simulation, decoder, compiler and halting proofs.
- [Examples](Examples/) checks the short runs, the general timing formulas and the supplementary table.
- [Shared](Shared/) supplies the binary difference identities and the local clock hypotheses used in the comparison.
- The [Tag9 namespace](Tag9/) comes from the [upstream project](https://github.com/nikat/minimal-universal-computing-system/tree/5ae5ddfb6b7b122b28c94344dd6853a89d17241e/lean). Tag7 imports its partial recursive functions, counter machines, WHILE compiler and supporting proofs. Only modules reached by the Tag7 build are included.

For the exact historical environment, use the [commit cited by the paper](https://github.com/nikat/minimal-universal-computing-system/tree/1eb0ce66c696d3f5f51b13a72a957394ff1ceb58).
