# Research contributions for Grundy2

OpenAI ChatGPT and Codex did most of the research work, including developing the insertion argument, formalizing the proof in Lean, constructing the finite certificates and drafting the manuscript. Nikita Miropolskiy selected the family, checked initial instances and directed the work.

## Question and starting point

Chakrawar stated Conjecture 3 and proved the finite reduction used here. His Theorem 16 covers the first three games with the stronger diagonal bound. Proposition 17 checks the conjectured conditions through m = 10. See [the original paper](https://hexagonmath.org/pdf/2611.01142v1).

Nikita Miropolskiy chose the family T(2, 4m+1), reported independent checks of the conjectured conditions through m = 20 and set the goal of a proof for every m. He requested a kernel-checked formalization that would run within practical CI limits.

## Argument and implementation

OpenAI ChatGPT and Codex developed the move-coordinate window and the insertion argument, found uniform boundary witnesses and worked out the two inductions. They implemented the proof in Lean, including the specialized reduction and the natural-coordinate formulation. They designed the packed certificates, the independent replay and the negative tests, and drafted the manuscript and verification guide.

## Scope

The mathematical conclusions rely on the Lean proofs. The earlier experiments and the separate Python counts are outside the proof. The thresholds concern the two stated translations with fixed band width. Minimal translation vectors and the other parameters of Conjecture 3 remain outside the scope of this paper.
