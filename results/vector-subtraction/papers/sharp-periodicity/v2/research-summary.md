# Research contributions and comparison for Grundy2 v2

OpenAI ChatGPT and Codex did most of the research work, including the move coordinates, the threshold formula, the proofs, the Lean formalization, the finite certificates, the independent checks and the manuscript. Nikita Miropolskiy selected the family, checked initial instances and directed the work.

## Question and result

[Chakrawar’s Conjecture 3](https://hexagonmath.org/pdf/2611.01142v1) asks for two translations of the full Sprague–Grundy function. Its $a=2$ case has $b=4m+1$. The [first edition](../v1/README.md) gave both periods and proved the exact lower thresholds for the stated band. It also gave the insertion theorem and one failure at length six.

The second edition determines the sharp starting point of the diagonal period for **every** band $0\le y-x\le D$. The formula includes the original threshold $p$ at $D=r-p+1$. It also gives zero through $D=b-2$ and an exact law $\tau(D+r-p)=\tau(D)+p$ for positive $D$. Both the theorem and the arithmetic identity are proved in Lean. The result concerns these particular translations.

## How the proof changed

The previous proof checked three strips in physical coordinates. The new argument compares records directly in move coordinates. At equal translated index sums it establishes the diagonal equality before the slanted equality. The endpoint $6L$ lets this argument include the smallest game. The two tests now check a boundary of each square. Three diagonal radii at second index zero, one and at least two give the three cases in the formula. Failures at offsets $(b-1,2)$ show that every positive step is sharp.

The slanted shift transports both the diagonal equality and its failure. This extends the first period of the threshold formula to arbitrary widths. The original case and the two explicit sharpness examples remain available separately.

For the comparison between sizes, a single induction on $L+i+j+20$ proves contraction on the larger record. Among 35 candidate cuts the four marks can exclude at most 34 when room is reserved for a predecessor. For a boundary test two residues are close or one is small. The transfer argument therefore needs only 29 candidate cuts. The base drops from $49\to51$ to $41\to43$.

The shorter-gap failure now holds for insertion at every odd starting size at least 41 and contraction at every odd size at least 43. These results include the old counterexample at 49 and 51.

## Scale and verification

The baseline is the [proof revision cited by v1](https://github.com/nikat/ai-math-results/tree/eea776dff007a28483fd26908f7313b64b4907a3/results/vector-subtraction). The table counts indexed records and distinct cut effects. The same physical position may have two representations.

| Measure | v1 | v2 |
|---|---:|---:|
| Physical band caps classified | One fixed cap | All nonnegative integers |
| Inductions in the gap argument | 2 | 1 |
| Certified boards | 25 | 21 |
| Indexed cells | 5,773,839,680 | 2,550,147,509 |
| Slanted comparisons | 998,079,730 | 33,129,840 |
| Diagonal comparisons required to match | 1,406,388,012 | 10,631,360 |
| Additional comparisons for the staircase failures | — | 840 |
| Insertion comparisons | 2,453,421,884 | 1,084,031,709 |
| PDF pages | 8 | 9 |

The two positive tests use about 98.2% fewer comparisons. The cell count falls by about 55.8%. The stronger theorem and its proof add a page to the manuscript. The code retains the earlier reduction for compatibility. The replay checks that the new proof is independent of it.

Run `make quick` for the counts, `make check` for the build and independent tests, and `make replay` for a separate kernel replay. The physical-coordinate program tests 4,284 bands in six games. The reverse checks cover 2,437,691,738 distinct contractions at sizes 43 and 45. The [verification guide](../../../VERIFICATION.md) explains their scope. All finite premises are Lean theorems.
