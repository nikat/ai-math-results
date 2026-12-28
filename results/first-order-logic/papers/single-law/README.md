# One law of minimum size for first-order logic with equality

[Topic](../../README.md) · [All papers](../README.md) · [Hart's paper](https://hexagonmath.org/2609.00134v1)

With Hart's structural identities fixed, the following single equation suffices for first-order logic with equality over nonempty domains.

$$
x \Longleftrightarrow \exists u\,[\neg\neg x \land
\neg((a=b)\land Y(a,a)\land \neg(x\land Y(b,u)))].
$$

The law costs **11** under Hart's §5.2 count. It contains five predicate occurrences, four negations, one equality and one quantifier. Every finite complete basis in this class has **total size at least 11**, regardless of the number of laws. The limit of two predicate slots applies to each law separately.

## Editions

<!-- editions:start -->
| Collection | Date | Manuscript | Main theorem in Lean | Archives |
| --- | --- | --- | --- | --- |
| [v1 · SingleLaw](v1/README.md) | 28 December 2026 | [PDF](v1/main.pdf) · [LaTeX](v1/main.tex) | Proved | [Zenodo](https://doi.org/10.5281/zenodo.25718184) · [Hexagon 2612.10366v1](https://hexagonmath.org/abs/2612.10366v1) · [aiXiv 2612.11776v1](https://aixiv.online/abs/2612.11776v1) |
<!-- editions:end -->

## Verification

The statements below use the namespace `HartBasis`. The [main theorem](../../lean/SingleLaw.lean) is `Schema.optimal`.

| Claim | Lean declaration or source | Scope |
| --- | --- | --- |
| A single schema is valid | [Schema.candidateValid](../../lean/HartBasis/SingleWitness.lean) | Ordinary semantics. The witness is the value of the first parameter. |
| The five laws are derivable | [Single.five](../../lean/HartBasis/SingleUpper.lean) and [Schema.candidateBasis](../../lean/HartBasis/SingleWitness.lean) | Every auxiliary equation used by the shared derivations is derived from (L). |
| Structural rules alone are insufficient | [Schema.noEmpty](../../lean/SingleLaw.lean) | An empty family cannot be a basis. |
| An equality and a binder are necessary | [Schema.needsEdge and Schema.needsBinder](../../lean/HartBasis/Semantics.lean) | Total equality and constant-false existence, including closure under instances. |
| Three propositional obstructions | [Schema.needsHex, Schema.needsId and Schema.needsTop](../../lean/HartBasis/Projection.lean) | Each algebra must invalidate some projected law. The witnesses may differ. |
| Cost of a projected law | [Hexagon.short](../../lean/HartBasis/Hexagon.lean) and [SingleLower.projectedLower](../../lean/HartBasis/SingleLower.lean) | Failure in the hexagon alone requires cost 7 or more. Failure in all three tests requires cost 9 or more. |
| Sum of projected costs | [Schema.projectedTotal](../../lean/SingleLaw.lean) | If the hexagon witness costs less than 9, a distinct law contributes at least 2, giving a sum of at least 9. |
| Minimum total size | [Schema.splitTotal, Schema.minimumTotal and Schema.candidateCost](../../lean/SingleLaw.lean) | The projection omits all equality edges and binders. At least one of each is necessary. The singleton attains the bound of 11. |
| Semantic completeness | Hart, Theorem 9 | External theorem for concrete formulas. The notation and equality-forest convention are matched on paper. |

The [common calculus](../../lean/HartBasis/Schema.lean) records the structural steps, substitutions and five target laws. The [independent check](../../scripts/check_single.py) regenerates the 76 table entries with ordinary truth tables. The Lean kernel checks the certificate without using the script.
