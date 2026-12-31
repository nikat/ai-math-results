# Using only the support of the planned inventories

The [336-level estimate](finite-block.md) uses alphabet sizes valid for every physical outcome. A smaller block follows by counting words of **positive limiting mass**. It uses the same product quotas on every finite input, including the floors, the spare pairs and the height-six filter.

For $k$ full levels let $m$ denote the mean of this program on $2^k-1$ keys. Both rows below satisfy $(m+2(k+2))/2^k<c$. The joins of [Section 2](main.tex), with the cost estimates from [Appendix A](supplement.tex), give the bounds in the last column.

| $k$ | $c$ | Mean on every size $n$ |
| ---: | ---: | ---: |
| 189 | 1.518977 | $\le 1.518977n+2^{189}$ |
| 215 | 1.518976305915 | $\le 1.518976305915n+2^{215}$ |

These blocks are existence witnesses. The [rational check](check_support.py) verifies the finite support counts and error budgets. The argument selecting these particular sizes is on paper.

## Three estimates for exceptional types

Use the notation of Appendix A. In particular $\epsilon_h$ and $\delta_h$ are expected $\ell^1$ errors from the limiting histogram and pair frequencies per output position. All types count in the distance, including those of zero limiting mass. Write $D_h$ for a bound on the number of types of **positive** limiting mass. Set $N=2^{k-9}$ so that at every height through eight there are at least $N$ positions.

**Sampling.** Condition on the incoming history. Let $Y_i$ be the empirical fraction of type $i$, $y_i$ its conditional mean and $x_i$ its planned fraction. Outside the planned support $\mathbb E|Y_i-x_i|=y_i=|y_i-x_i|$. On the support add at most $\sqrt{y_i/N}$ to $|y_i-x_i|$ by the conditional variance bound on sums of independent indicators. Since $\sum_i y_i\le1$, Cauchy–Schwarz and the column contraction of Appendix A give

$$
\epsilon_h\le\delta_h+\sqrt{D_h/N},\qquad \delta_2=0 .
\tag{1}
$$

**Sampling by cumulative floors.** Measure the input histogram per input position, let $e$ be its error and put $D=D_{h-1}$. Write $n'=2N_h$ for the number of input positions. The two proportional samples together differ from their integer versions in norm by at most $D/n'+e$. Indeed each type of positive planned mass costs at most $1/n'$. For all the other types use the total mass available in the two disjoint lists, at most $e$.

**Cell floors.** For a planned cell $x$ and an empirical cell $y$ before its floor,

$$
\left|x-\frac{\lfloor n'y\rfloor}{n'}\right|
 \le |x-y|+\min(x,1/n').
\tag{2}
$$

When the floor is below $x$, the left side is bounded by both $x$ and $|x-y|+1/n'$. Otherwise $|x-y|$ alone suffices. Thus the extra cost of flooring a table is at most its **planned support size** divided by $n'$. This is why a possibly much larger set of empirical types causes no trouble.

## Pair errors

Before rounding, Appendix A bounds the designated product error by $3e$ and the change in the ordinary pools by $5e$. The cumulative floors preserve the sample sizes. The preceding estimates therefore give at most $4e+D/n'$ for the designated product and $6e+D/n'$ for the ordinary pools. The ordinary products have Lipschitz constant $5/2$, giving total error at most $19e+7D/(2n')$ before the cell floors. At most three tables each cost $D^2/n'$ by (2). At height five pairing the remaining copies costs at most this whole error again, since the planned tables have the full pair mass. At later passes the remaining pairs retire.

Multiply by two to measure pairs per output and use $N_h\ge N$. Including the first two allocations from Appendix A gives

$$
\begin{aligned}
\delta_3 &\le5\epsilon_2+10/N, &
\delta_4 &\le705\epsilon_3+98/N,\\
\delta_5 &\le76\epsilon_4+14D_4^2/N, &
\delta_h &\le38\epsilon_{h-1}+7D_{h-1}^2/N\quad (h=6,7).
\end{aligned}
\tag{3}
$$

At the last pass only two tables can affect the correction. The ordinary left table feeds no further pass. On a designated pair the left side wins with probability $1/2$. Conditional on a left win, the change is at most $1+17(1+\mathbb E |w|)\le35$ in absolute mean, using the price-of-a-letter bound and including the formation visit. On a pair from the continuing pool, a reservation occurs with probability $2/511$, and the untouched child wins with conditional probability $1/2$. On that win the charge is at most $1+17\mathbb E |w|\le18$ in absolute mean. The hypothetical word $w$ has mean length at most one on each branch. The two bounds per pair are therefore $35/2$ and $18/511$.

Write $\delta_8^*$ for the expected sum of the two table errors weighted by one and $1/510$, respectively. The cost error at height eight is at most $18\delta_8^*/512$ after normalization. If $l,r,b$ count planned left, right and continuing types at height seven, (2) gives

$$
\delta_8^*\le38\epsilon_7+
  (4D_7+lr+\tbinom{b+1}{2}/510)/N.
\tag{4}
$$

## Counting the supports

Use the support of each distribution in Section 5. Write $U(A,B)$ for all unordered pairs of child words in $A\times B$ with mark $U$. Use $D(A,B)$ for ordered pairs with the first child winning. A union is a set of words, so a word produced in two ways is counted once. Write $L A$ and $H A$ for the unions of positive output supports of one visit to a word in $A$. On an input with mark $U$, let $M A$ retain just the branch sending a low letter to the chosen child. This is the support version of $\nu^-$.

Start with $X_5=X\cup Z$ and $W_5=\operatorname{supp}(\nu_5)$, identifying a class with its positive support. Both components of the left mixture have positive mass. The [starting components](check_prices.py) give each set as a union of products of two 31-key supports, retaining the score restriction within each component. For $i=5,6$ the next supports are

$$
X_{i+1}=U(L X_i,X_i),\qquad
Y_{i+1}=D(H W_i,W_i),\qquad
W_{i+1}=U(M W_i,W_i).
\tag{5}
$$

Here $X_6,X_7$ are the new left candidate supports. At height six the proportional remainder has the same positive support as the left source. Each $Y$ counts the right candidates. The three roles are counted separately even when they contain identical words.

For explicit evaluation at height five use the following rules. In $U(A,B)$ take both orientations, in $D(A,B)$ only the given one. In each orientation $H$ gives $D(HA,B)$. The branch emitting low sends a low visit to $A$. Pair its regular outputs with $B$ under $U$ and any free returns with $B$ under $Q$, retaining the free side first. The union of the high and low branches gives $L$. The 31-key visits use the [local kernels](check_inventory.py). Each required 63-key input has mark $U$ or $D$, as checked by the recursion. A $Q$ result can occur on the last step.

To apply (5) twice we need just eleven supports at height five, listed here with the subscript omitted.

$$
W,\ MW,\ LW,\ HW,\ LMW,\ HMW,\quad X,\ LX,\ HX,\ LLX,\ HLX .
$$

For example, the three extra supports needed at height six are

$$
\begin{aligned}
M W_6&=U(LMW,W)\cup U(LW,MW),\\
H W_6&=D(HMW,W)\cup D(HW,MW),\\
L X_6&=U(LLX,X)\cup U(LX,LX)\cup D(HLX,X)\cup D(HX,LX).
\end{aligned}
$$

To count a family of unions of products, group child words by the sets of first and second factors containing them. Membership of a parent word in each named union depends only on those two groups and the root mark. For $U$ check both orientations, using $\binom{a+1}{2}$ for two children from the same group of size $a$. Multiply the two group sizes in every other case. Group the resulting words by the named unions containing them. Repeat with these group sizes at the next height. This requires just 19, 12 and 4 nonempty groups, respectively, among words in the listed unions.

| Height | $X_i$ | $Y_i$ | $W_i$ |
| ---: | ---: | ---: | ---: |
| 5 | 213 | unused | 951681 |
| 6 | 1537434 | 2201610260271 | 4104574760064 |
| 7 | 98354130756525 | 74685008328941467800254208 | 160628484563669762416644672 |

The last row supplies $l,r,b$ in (4). The 31-key law has 586 words. At height five, to include all roles and the price of every output, use the full alphabet bound $5\cdot105057^2<2^{36}$ of Appendix A. Thus

$$
(D_2,D_3,D_4,D_5,D_6,D_7)=(5,51,586,2^{36},2^{43},2^{88})
$$

suffices. No count of the height-eight output alphabet is required.

## Error budget and reproduction

Take $k=215$ and $N=2^{206}$. Substitution in (1) and (3) bounds $\epsilon_h$, from height two through seven in order, by

$$
2^{-101},\quad 2^{-98},\quad 2^{-88},\quad
2^{-81},\quad 2^{-75},\quad 2^{-58}.
$$

The same bounds cover the corresponding $\delta_h$. Equation (4) gives $\delta_8^*<(9/8)2^{-42}$. With the six earlier comparison prices from Appendix A this gives

$$
|m/2^{215}-S_{214}|
\le6\cdot8\cdot 2^{-58}
+\frac{18}{512}\frac98\,2^{-42}
<10^{-14}.
$$

At $k=189$ each rounding term increases by a factor $2^{26}$ and each sampling term by $2^{13}$. The recurrences have nonnegative coefficients, so multiplying both sides of the error budget by $2^{26}$ suffices. In each case use $S_{k-1}<\rho$ from the signed tail and the corresponding [Lean upper endpoint](../../../HeapBounds/ShortGrid.lean). The slack for the block and the joins follows from

$$
\begin{aligned}
10^{-14}+\frac{2(215+2)}{2^{215}}
 &<1.518976305915-1.5189763059149868007,\\
2^{26}10^{-14}+\frac{2(189+2)}{2^{189}}
 &<1.518977-1.518976305944523.
\end{aligned}
$$

For $n<2^{k+1}$ the same base estimate $2n\le cn+2^k$ holds in both rows. The induction also permits every larger $k$, including the earlier sufficient sizes 224, 336, 384 and 512. The independent alphabet argument in Appendix A needs no support calculation.

Run `python3 -B check_support.py` from this directory. A second calculation checks all the groups by scanning explicit rows of possible 31-key child words and using ordered pairs at the next two heights. Direct visits to all 213 words in $X_5$ check the five corresponding sizes. The two counting methods share the local kernels. The script also checks both error budgets directly, squaring nonnegative gaps for the square roots. The [Lean file](../../../HeapBounds/SparseBudget.lean) verifies the sampling inequality and the variance estimate, the two rounding bounds, the Lipschitz constants for the two product tables and the budget arithmetic. Theorem `ConcreteRun.validAt` realizes the normalized ledger `(book k).f8` by a program at each $k\ge9$. Theorems `SparseBudget.at189` and `SparseBudget.at215` assume `Accounted` for that ledger. This assumption includes (1), (3), (4) and the bound on the comparison error by the sum of the seven charges. Applying these estimates to the concrete finite counts, including the role supports from (5), still uses the paper proof. The asymptotic existence theorem has no such premise.

OpenAI ChatGPT and Codex did most of the research, proofs, calculations and writing under the direction of Nikita Miropolskiy.
