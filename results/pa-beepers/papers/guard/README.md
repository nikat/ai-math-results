# A 25-state binary Turing machine whose infinite beeping is independent of Peano arithmetic

[Topic overview](../../README.md) · [Verification](../../VERIFICATION.md) · [Lean certificate](../../lean/Guard/Results.lean)

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · Guard25 and Guard26](v1/README.md) | 27 December 2026 | [PDF](v1/main.pdf) · [LaTeX](v1/main.tex) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25698420) · [Hexagon 2612.09666v1](https://hexagonmath.org/abs/2612.09666v1) · [aiXiv 2612.11484v1](https://aixiv.online/abs/2612.11484v1) |
<!-- editions:end -->

The binary state bounds improve on Stair26 by one state each. The five-symbol [Stair-36](https://github.com/Mira-Cult/math/blob/85b63806bb4c38a7615f8bb7b33cc95835236d92/turing-machines/pa-independent-beepers/extensions/stair36/PROOF.md) already implements the positive update without padding and a linear restart. Guard25 realizes the update on a binary tape and changes the restart seed.

The two signal predicates observe opposite ends of the same move. Their agreement on the standard run is a simulation theorem. The independence proof uses separate PA witness bounds for the two arithmetizations.

## Proof map

Names in the Guard modules have the prefix `Guard.`. The [edition metadata](v1/edition.json) records the fully qualified names. The main entry point is [Guard.certificate](../../lean/Guard/Results.lean).

| Paper | Lean sources | Scope |
| --- | --- | --- |
| §§1–2 | [Table](../../lean/Guard/Table.lean), [Projection](../../lean/Guard/Projection.lean) | Parse both literal files, count states, check totality and project every step. `beepAt_iff_marked` uses the same move index for both. |
| §2 | [Quotient](../../lean/Guard/Quotient.lean) | `noMerge25` and `noMerge26` exclude proper direct quotients preserving the stated observations. |
| §§3–4 | [Base](../../lean/Guard/Base.lean), [Restart](../../lean/Guard/Restart.lean) | `m25_cold_boot` reaches [3] at 66. `m25_restart` gives the endpoint, duration and one specified signal time. |
| §§4–6 | [Phases](../../lean/Guard/Phases.lean), [Copy](../../lean/Guard/Copy.lean), [Positive](../../lean/Guard/Positive.lean) | `m25_positive` proves the next dispatch and silence on the whole half-open interval for an arbitrary stripped prefix. |
| §§6–7 | [Trajectory](../../lean/Guard/Trajectory.lean), [Projection](../../lean/Guard/Projection.lean) | `m25_trajectory` bounds the time between dispatches by 400(s+2)³. `sim25` and `sim26` instantiate the two library interfaces. |
| §7 | [Rank](../../lean/BeeperPA/Worm/Rank.lean), [Plays](../../lean/BeeperPA/Worm/Plays.lean) | Descent and growth of the terminal zero count, specialized to zero padding. |
| §§8–9 | [Spec](../../lean/BeeperPA/Spec.lean), [MarkedPA](../../lean/BeeperPA/MarkedPA.lean), [PAOrdinalAnalysis](../../lean/BeeperPA/PAOrdinalAnalysis.lean) | Exact formulas, PA syntax, soundness and bounds on witnesses. |
| §§1, 9–10 | [Results](../../lean/Guard/Results.lean) | Closedness, truth, infinitude and both nonderivability statements for each machine. |

The handwritten proof obtains 64(s+1)² in §6. Lean uses the weaker cubic bound and the library's general polynomial estimate for seed times. The table comparison with Stair26 in §10 is a calculation on the programs. The [finite dispatch check](../../scripts/dispatch.py) reproduces the counts in §6 for each table. The [bounded search](../../scripts/orbit.cpp) is an additional experiment outside the proof. No claim of optimality or absolute priority is made.
