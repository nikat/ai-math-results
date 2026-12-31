# An explicit, very large perfect block

This supplementary argument concerns the quota construction of [Sections 3–5](main.tex). The two theorems in the manuscript do not need it. It gives a finite witness, with no claim of practicality. The supplementary [Lean estimate](../../../HeapBounds/ShortGrid.lean) gives the rate used below. The inventory estimate and this particular block size are paper results. A [different count](support.md) reduces the size to 215 levels, or 189 at the original slope, by counting the positive supports of the product distributions.

**Claim.** Take $k=336$ full levels, so the edge height is $K=335$. For the mean $m$ of the paper's program on $2^{336}-1$ keys,

$$
\frac{m+2(336+2)}{2^{336}} < 1.518976305915 .
$$

Consequently the joins in Section 2 give a family with expected cost at most

$$
1.518976305915n+2^{336}
$$

for every $n$, and hence the same bound at the slope $1.518977$ in the manuscript. The point is to bound the difference between the actual finite mean and the sum $S_K$ for limiting inventories. The height tail alone would leave that difference uncontrolled.

## Sizes and errors

At edge height $h$ there are $N_h=2^{336-h-1}$ positions. Up to and including height eight every population has at least $N=2^{327}$ positions. Normalize counts by the number of positions at their own height, including positions no longer eligible for selection.

Keep the five seven-key types, then the held class and the ready codes, then the normalized 31- and 63-key histograms. At heights six and seven keep just the three possible active roles with their words. A retired position then contributes the zero vector. No output histogram at height eight is needed. Role tests use the physical outcome before normalization. For the next allocation and its conditional prices the resulting role and word suffice.

Here is a bound on the number of coordinates, valid even for words of limiting frequency zero. Guards are first formed at height four. No ordinary descent creates a guard at a lower node. At height two there are at most $3+4+2=9$ words after any visits. The two triples are unordered in $U$, ordered in $D$, and the first triple in $Q$ is a directed skeleton. At height three this gives at most

$$
\binom{10}{2}+9^2+4\cdot9=162
$$

words. In the last term the skeleton has a directed root and hence at most four choices. At each higher node allow all five letters. Through height six even four roles give fewer than $4\cdot162^8\,5^7<2^{79}$ coordinates at the largest height.

At height seven we need only the active words. Write $r(t)=\binom{t+1}{2}$, and bound the numbers of possible subwords at heights three through seven by

$$
\begin{aligned}
a&=162,\\
b&=r(a)+3a^2+9^2a=105057,\\
c&=r(b)+b^2+a^2b,\\
d&=r(c)+c^2,\\
e&=2r(d)+d^2<2^{139}.
\end{aligned}
$$

The terms in $b$ count $U$, then $D,E_0,E_1$, then $Q$ with a directed skeleton. Each height-five subtree of an active height-seven block starts as an unreserved $U$. Later visits in the active pools are ordinary. They cannot create a guard at height five. Hence $c$ counts $U,D,Q$ alone. No $G$ leaves height five, so heights six and seven have only $U,D$ in the active population. At height seven two roles require $U$ and the third requires $D$. Take $D_h=2^{79}$ through height six and $D_7=2^{139}$.

Use the $\ell^1$ norm. Let $\epsilon_h$ denote the expected distance from the planned histogram. For $3\le h\le8$, let $\delta_h$ be the expected distance of the **pair counts per output position** from their planned values. Include the policy and the two input types. Count every job through height five. At the upper passes keep the designated and active ordinary tables, since retired ordinary merges have zero correction.

Conditional on the history before a batch, the jobs are independent as in Section 4. The sum of the coordinate variances of the count vector is at most $N_h$. Each job contributes a coordinate unit vector or zero, so its sum of second moments is at most one. Cauchy–Schwarz gives an expected distance at most $\sqrt{D_h/N_h}$ from the conditional mean of the normalized histogram. Each column of the map from pair frequencies to that mean is a subprobability vector. The map contracts the norm. Thus

$$
\epsilon_2\le\sqrt{D_2/N},\qquad
\epsilon_h\le \delta_h+\sqrt{D_h/N}\quad(3\le h\le7).
$$

## A uniform estimate for allocating pairs

We show that

$$
\delta_h\le 2^{10}(\epsilon_{h-1}+D_{h-1}^2/N).
$$

Fix the input histogram and let $e$ be its distance from the planned one. In the estimates below write $n=N_{h-1}$, $D=D_{h-1}$ and first measure the pair counts per **input** position. Multiply by two at the end. A sorted list of $a$ types contains at most $a-1$ pairs crossing a type boundary. Replacing one such pair by half a same-type pair at either end costs at most $2/n$ in norm.

**Height three.** Before rounding, the mixed quota per input is the minimum of the two available fractions and $999\cdot2/21000$. Its variation is at most $e$. Removing both endpoints of each mixed pair leaves variation at most $3e$. The mixed and same-type pair frequencies therefore change by at most $e+3e/2$. Rounding the mixed quota adds at most $2/n$ and the four possible crossings at most $8/n$. Splitting the $(2,2)$ count into held and ordinary parts by a fixed cap is nonexpansive, since the two parts are nondecreasing and sum to the original count.

**Height four.** For each of at most 50 ready codes, the cumulative number booked by held partners is the smaller of the held count and the ready prefix count. Its normalized value changes by at most $e$. Taking adjacent differences costs at most $100e$ in total. The remaining ready histogram has error at most $101e$. The extra $(13,18)$ quota therefore changes by at most $101e$, leaving error at most $303e$ before the final sorted pairing. In all the variation is at most $(100+101+303/2)e$, plus at most $98/n$ for crossings.

**Heights five to eight.** For a nonnegative vector $a$ write $|a|$ for its mass and $\bar a$ for its normalized law. Take the law arbitrarily at mass zero. For $t\le\min(|a|,|a'|)$,

$$
t\|\bar a-\bar a'\|_1\le 2\|a-a'\|_1.
$$

Indeed, multiply the left norm by the smaller mass and use the triangle inequality and the bound on the difference in masses. Also the distance between two products of probability laws is at most the sum of the two factor distances.

Let $a,b$ be the disjoint candidate histograms and $p=\min(|a|,|b|)$. The two input errors sum to at most $e$ and the difference of the two values of $p$ is at most $e$. Separating off the difference in mass first, the change in $p\bar a\otimes\bar b$ is at most $3e$. The two samples $p\bar a,p\bar b$ together change by at most $4e$. Therefore all ordinary input pools together change by at most $5e$. At height five subtract both samples from the input. Later subtract only the left sample from the disjoint ordinary sources, including the extra class at the first pass.

For a pool $c$ the ideal unordered table is the image of $|c|\bar c\otimes\bar c/2$ under forgetting order. Its variation is at most $5/2$ times that of $c$, by the same inequalities. Hence the total variation before rounding is at most $18e$.

Cumulative cuts cost at most $2D/n$ for both samples. They preserve the two sample sizes, so change the designated product by at most $2D/n$. Their effect on the ordinary products is at most $5D/n$. Flooring the entries of at most three tables costs at most $3D^2/n$. At height five count at most that much again for the ordinary pairs made of spare copies. At the upper passes all such pairs retire. The total rounding error is at most $14D^2/n$.

Double the three estimates to convert to output units. The largest multiplier of $e$ is $705$ at height four, and the largest multiplier of $D^2/n$ is at most $196$. Both are below $2^{10}$. Taking expectations proves the uniform estimate. At the last pass the same calculation gives the sharper bound

$$
\delta_8\le 36\epsilon_7+28D_7^2/N.
$$

## Price of the inventory error

Put $u=2^{-124}$. For $h\le6$ both $D_h^2/N$ and $\sqrt{D_h/N}$ are at most $u$. Start with $\epsilon_2+u\le 2u$. For $3\le h\le 6$,

$$
\epsilon_h+u \le \delta_h+2u \le 2^{11}(\epsilon_{h-1}+u).
$$

In particular $\epsilon_6+u\le 2^{45}u=2^{-79}$. The last two steps use the larger alphabet only when required.

$$
\begin{aligned}
\epsilon_7 &\le 2^{10}(\epsilon_6+u)+\sqrt{D_7/N}
 \le 2^{-69}+2^{-94}<2^{-68},\\
\delta_8 &\le 36\epsilon_7+28D_7^2/N
 <36\cdot2^{-68}+28\cdot2^{-49}<2^{-44}.
\end{aligned}
$$

Every preceding error through height seven is less than $2^{-68}$.

The exact cancellation in Section 5 leaves seven places where a frequency error can enter.

1. The new formation charges at heights three, four and five use the three lower pair tables. The expected cost of the sevens is already exact.
2. The continuation at height five, including any initial flag, uses the 63-key histogram.
3. The three upper corrections use the three upper pair tables. Integrate the reservation and its test conditional on the pair type, keeping the joint filter at height six.

The ordinary ancestor charges depend only on size. The coefficients in these seven averages are all smaller than $2^7$ in absolute value, even before division by $2^{h+1}$.

For the immediate costs, through height four ordinary descent adds two tests to a child visit, a guard adds at most three to an open fill, and $Q$ adds at most two to a vacancy. Starting with triples this gives $2j+1$ tests for a visit at height $j$, $2j$ for an admissible vacancy and $2j-1$ for a directed vacancy. At height five an immediate resolution can cost eight tests for the child, two at the top and nine to refill a directed vacancy. Thus 19 and 18 suffice for an unreserved visit and a vacancy. Two additional tests suffice per higher level. On a path one first-visit decision can add two exposures and a comparison, giving the former estimate $22+2(j-5)$ at height $j\ge5$. The cost to complete an input at height five is at most $8\cdot1+4\cdot3+2\cdot5+7=37$ by summing the directed vacancies in pending children. No pending child propagates above height five, so the former completion bound $37\cdot 2^{j-5}$ holds.

Each lower formation uses at most two fills through height five and fewer than ten additional root or direction tests. An ordinary incoming word has mean length at most one. By the price-of-a-letter lemma, each upper correction therefore has absolute mean at most $1+2V_8=35$, including any formation visit. The two alternatives have equal initial completion prices. For the continuation at height five allow 37 for completion, 11 for ordinary visits and $1+11$ for the possible first-visit correction. All the stated costs are below $2^7$. Since $h\ge 3$, division by $2^{h+1}$ leaves a coefficient less than $2^3$.

It follows that

$$
\left|m/2^{336}-S_{335}\right|
\le 6\cdot 2^3\cdot 2^{-68}+\frac{35}{512}2^{-44}<2^{-47}.
$$

The signed tail in Section 6 gives $S_{335}<\rho$. It remains to pay for the frequency errors and joins. Indeed

$$
2^{-47}+\frac{2(336+2)}{2^{336}}
<\frac{131993}{10^{19}}
=1.518976305915-1.5189763059149868007 .
$$

The upper endpoint of the [length calculation](research-summary.md#a-tighter-lean-certificate-from-the-omitted-lengths) proves the strict block inequality. Using only Theorem 2, the same argument gives the original slope $1.518977$ since the available margin is then $694055477/10^{15}$.

## Joins

Use the induction in the joins lemma, including its base estimate. Bottom-up sifting on a complete tree costs at most $2n$. Indeed the number of vertices with a descendant at distance $j$ is $\lfloor n/2^j\rfloor$ by the array indexing. Summing over $j\ge1$ bounds the sum of heights by $n$. Each sift costs at most twice the height. For a slope $c\ge 3/2$ and $n<2^{k+1}$ this costs at most $cn+2^k$. In the induction step the perfect child pays for the entire join, so the additive constant is used only once. This gives $2^{336}$ for the claimed family. The perfect-size induction also permits every $k\ge336$, in particular 384 and 512.

The [arithmetic check](check_v2.py) verifies these constants. This calculation uses a first absolute moment at each batch and does not require a bias estimate or strict separation of the cuts.
