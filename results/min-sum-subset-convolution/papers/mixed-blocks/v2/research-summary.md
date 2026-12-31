# Research summary for the second edition

Nikita Miropolskiy directed the project. OpenAI ChatGPT and Codex did
most of the research work, including the arguments, implementation,
checks and manuscript.

## Changes from the first edition

The first edition used a general rank bound to share inputs across
choices of local prefix. In this edition each output column has a
single input frequency after a Walsh transform. Grouping by that
frequency permits ordinary rectangular matrix multiplication.
The transform scales the output by a fixed power of two for each
letter. The algorithm accounts for every padding letter during
the exact division.

The paper develops a finite version of the polynomial multiplication
constructions of Pass and Uznański. Polynomial substitutions,
interpolation on independent copies and coefficient extraction give
an exact integer formula. Theorem 5 and its Lean proof describe
this step separately from the convolution algorithm.

The global covering construction uses cyclic shifts of rows in a
fixed-height rectangle. The variance bound leaves few deficient
columns. A common finite greedy table covers most positions and
the remaining colour assignments are enumerated. Four weighted
counts guide the choice of linear masks. A column chosen once is
valid for every longer initial segment in the same matrix.

The numerical coordinates share one cyclic group. Two guard bits
per coordinate exclude all carries in the biased test. The ordinary
suffix sits below those coordinates. Its prescribed input and
output weights rule out all binary carries in an accepted sum,
so a single group product handles a variable suffix width.

## What changed in the bounds

The first edition gave time base 2.79823 at space base 2.588 under
a general rank estimate. The present proof gives time base 2.80645755
at space base 2.58048 using an integer formula proved in the paper.
The smaller space bases have their own time bounds. The seven pairs
are feasible choices with strict slack. Optimality is open.

## Scope of verification

The Lean theorem `MSSC.Edition2.signed_bounds` covers all seven
designs. Each one has a single finite program for every dimension,
bit width and pair of signed input tables. The proof covers the
integer multiplication formula, the Walsh reduction, numerical
estimates, generation of the masks and orders, selection of the
numerical coordinates, correction of moving hits and recovery of
both flags on the original output indices. Repeated witnesses are
harmless because the algorithm tests positivity.

The rational arithmetic script checks the finite profile inequalities
independently. These calculations provide a way to inspect the
constants without trusting floating-point approximations.
