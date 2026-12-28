# Verifying the minimum total size

Use the pinned [Lean 4.37.1](lean-toolchain), its standard library and Python 3.10 or later. Run the following commands in the topic directory.

| Command | Purpose |
| --- | --- |
| `make quick` | Regenerate the 76 table entries and compare them with the certificate. |
| `make check` | Build the Lean proof, print axiom dependencies and run the independent Python check. |
| `make replay` | Replay all compiled modules in the kernel after the build. Set `REPLAY_THREADS=1` to reduce memory use. |
| `make paper` or `make single-paper` | Rebuild the six-page manuscript with Tectonic. |

## Statement

[HartBasis.Schema.optimal](lean/SingleLaw.lean) excludes the empty basis and exhibits a single law of size 11. It proves that every finite basis in the stated class has total size at least 11. The two-slot limit applies separately to each law. A [basis](lean/HartBasis/Schema.lean) consists of valid equations from which all five Hart laws are derivable.

## Lower bound

1. [Projection](lean/HartBasis/Projection.lean) shows that for each of the three propositional tests some law must fail. The witnesses can differ.
2. [Schema.projectedTotal](lean/SingleLaw.lean) proves a projected total of at least 9. A law failing the hexagon test costs at least 7 after projection. If it costs less than 9, a different law must contribute at least 2.
3. [Schema.needsEdge and Schema.needsBinder](lean/HartBasis/Semantics.lean) force two further occurrences across the family. [Schema.minimumTotal](lean/SingleLaw.lean) sums the three contributions.

The [audit](lean/Audit.lean) lists the declarations. The main theorem depends on `propext`, `Classical.choice` and `Quot.sound`. The [Python program](scripts/check_single.py) regenerates the finite tables independently of the Lean proof. The kernel verifies the certificate without using Python.

The correspondence with Hart's notation, the use of equality forests and Hart's completeness theorem remain outside Lean.

## Provenance

The definitions follow [Anthony Hart's presentation](https://hexagonmath.org/2609.00134v1), in particular Definitions 2, 4 and 5 and the size convention in §5.2. Nikita Miropolskiy proposed the optimization question and the hexagon test. OpenAI ChatGPT and Codex did most of the research, including the proof and its Lean formalization.
