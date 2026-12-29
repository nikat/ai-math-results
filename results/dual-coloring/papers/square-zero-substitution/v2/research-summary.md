# Research and verification record

Nikita Miropolskiy set the goal of a classical base-two algorithm for arbitrary simple graphs and requested a formal complexity bound with bounded machine words. OpenAI ChatGPT and Codex did most of the research, formalization, testing and writing under his direction.

## What changed in this edition

The partition identity, the local changes of basis, the sampling distribution and the one-sided decision guarantee carry over from the first edition. The new proof follows the algorithm through bounded arithmetic, allocation of array segments, encoding of the control stack and execution of the scalar controller. A separate fixed program computes the width of one random sample. The final statement includes a direct count of terminal outputs on the valid tape space and an explicit upper bound for its length in bits.

## Scope

The Lean theorem concerns an abstract word RAM with the input matrix and random words already laid out in memory. The complexity measure charges one unit per supplied random bit. It does not certify a physical random source, a particular processor or the Python code. The formal decision algorithm uses no matching kernel and gives no practical crossover estimate.

The proof and verification instructions are linked from the [edition overview](README.md).
