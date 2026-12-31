# A second term for the adaptive construction

This note studies the program of [Sections 3–6](main.tex). It is separate from both main theorems. The [Lean proof](../../../HeapBounds/PerfectCost.lean) verifies the perfect-size result using strengthened inventory lemmas in the same project. The [Lean supplement](../../../HeapBounds/ShapeCost.lean) proves the bounds on the digital sum in (3), including sharpness. Relating the sum to the mean cost uses the paper argument below. The letter $K$ counts edges, and $M_K=2^{K+1}-1$.

**Perfect sizes.** If $T_K$ is the number of comparisons on $M_K$ keys, then

$$
\mathbb E T_K=\rho M_K-K+O(1).
$$

The main paper needs only convergence in mean of the frequencies. The second term uses a bound for the bias of each frequency. We first prove that bound, then use one adaptive population for every size. Treating the perfect sides separately could lose a constant per side, obscuring the logarithmic term.

## Bias of the finite tables

Run all adaptive passes on a population large enough to form $N$ blocks of 511 keys. The lower levels then have $2^{8-h}N$ positions at edge height $h$. No condition on $N$ beyond positivity is needed. Each pass has an even number of inputs. Unused copies from the tables can always be paired.

Normalize each count by the number of positions at its height. For each frequency $X$ and planned value $x$ we need

$$
|\mathbb E X-x|=O(1/N),\qquad
\mathbb E(X-x)^2=O(1/N).
\tag{1}
$$

Use the coordinates of the inventories and pair counts in the [finite-block note](finite-block.md). In particular, include all the outputs at height five. At higher passes keep the three active tables. A retired ordinary pair has zero correction regardless of its two inputs.

The initial seven-key frequencies satisfy (1) by independence. Fixed linear combinations and uniformly bounded errors of size $O(1/N)$ preserve (1). This covers the cumulative floors, the cell floors and all pairs that cross type boundaries in a sorted remainder, since there are finitely many types. Floors in a product table leave a bounded number of copies. They are handled by the ordinary spare rule.

A minimum with unequal limiting arguments also preserves (1). The probability of taking the other branch is $O(1/N)$ by the second moment bound, and all the variables are bounded. Here are the strict cuts.

- The quota for $(0,3)$ is strictly below either supply. The fraction of pairs of type $(2,2)$ is $8/21<1/2$.
- The booking of held partners stops strictly inside code 18. Its residual count $8752/39375$ per eventual 31-key block is positive and smaller than its initial count $3667/13125$. The remaining count $9998/39375$ of code 13 is strictly larger than the residual count of code 18.
- At height five $64/9765>2/315$. At heights six to eight the three strict supply inequalities in Section 5 apply. Each ordinary pool used in the calculation has positive limiting mass.

The other operation is $AB/D$, with $0\le A,B\le D$ and limiting values $a,b,d$ with $d>0$. This covers both proportional cuts and products. Put $u=a/d$, $v=b/d$. Then

$$
\frac{AB}{D}=vA+uB-uvD+\frac{(A-uD)(B-vD)}{D},
\tag{2}
$$

with both quotients interpreted as zero if $D=0$. Write $Q=B/D$ with the same convention. Since $0\le Q\le1$ and $d(Q-v)=B-b-Q(D-d)$, the remainder $R$ satisfies

$$
|R|\le D,\qquad d|R|\le |A-uD|\,(|B-b|+|D-d|).
$$

Cauchy–Schwarz and (1) give $\mathbb E|R|=O(1/N)$, hence also $\mathbb E R^2=O(1/N)$ by boundedness. The argument works even when the observed denominator vanishes.

Conditional on the history before a batch, the mean of each output coordinate is a fixed linear combination of the input pair frequencies, and the conditional variance is $O(1/N)$ by the one-batch lemma. Taking expectations and using the conditional variance identity proves (1) inductively. The argument includes the role assigned to the touched child before normalizing and the joint acceptance test at height six.

For $N=2^{K-8}$ use the exact cancellation in Section 5. Every price multiplying one of these frequencies is deterministic and bounded uniformly in $K$. In the expectation of the resulting linear expression we can replace $X$ by $x$ with error $O(1/N)$, by the first part of (1). Consequently

$$
\mathbb E T_K=2^{K+1} S_K+O(1).
$$

Section 6 gives $K-4\le 2^{K+1}(\rho-S_K)\le K+10$. Subtracting proves the claim on perfect sizes. The [two-height estimate](two-heights.md) gives a limiting constant for the term $2^{K+1}(\rho-S_K)-K$. The error from the frequencies remains bounded, so this alone gives no limiting constant for the cost of the actual program.

## One population for all sizes

**Claim.** There is a deterministic family on complete trees with

$$
\mathbb E T(n)=\rho n-\sum_{j=1}^k g\left(\left\{\frac{n+1}{2^j}\right\}\right)+O(1),
\qquad
g(x)=\frac{1+x^2}{1+x},\qquad k=\lfloor\log_2(n+1)\rfloor.
\tag{3}
$$

Braces denote fractional part. In particular the exact slope $\rho$ admits a uniform additive constant. For this family the lower and upper limits of $(\rho n-\mathbb E T(n))/\log_2 n$ are $17/20$ and $1$. This is a separate construction for the all-size assertion. It uses neither a fixed perfect witness nor a separate population for each perfect component. The statement concerns this family's mean. It supplies only an upper bound for the optimum.

### The path and its perfect sides

Let $B=512$ and $s=k-9$. For $s\le0$ use any fixed correct program. Otherwise follow a path of $s$ edges starting with $n_0=n$ keys. At step $i<s$ put

$$
k_i=k-i,\qquad x_i=\frac{n_i+1}{2^{k_i}}-1,\qquad
b_i=\lfloor 2x_i\rfloor,\qquad d_i=s-i-1+b_i.
$$

Detach the right child when $b_i=0$ and the left child when $b_i=1$. Indeed the bottom level fills on the left first. The detached side is perfect, with $u_i=B2^{d_i}-1$ keys. The other child has $n_{i+1}=n_i-1-u_i$ keys. Thus $x_{i+1}=2x_i-b_i$, also defining $x_s$, and $x_i=\{(n+1)/2^{k_i}\}$ throughout. Even at a perfect subtree this convention works. At the bottom $511\le n_s\le1022$. Write

$$
N=\sum_{i<s}2^{d_i},\qquad n=BN+n_s.
$$

Each $d_i\ge0$ occurs at most twice.

Form all $N$ blocks of 511 keys together by Sections 4–5, including the retired jobs, stopping before completion. Denote the cost so far by $C_N$. Place the outputs in the $N$ terminal positions on the perfect sides, by the proportional allocation below. Sort the bounded residual tree on $n_s$ keys in decreasing array order. On each subsequent visit return the larger of the offered key and the maximum, keeping the rest sorted. This is an ordinary visit at the interface. The maintained total order describes all the remaining constraints.

Other keys are used for ordinary vacant fills from the bottom up. Retain directions at these nodes exactly as in Section 3, with no exchanges of unequal subtrees. Finish the heap after the last fill. As usual, all scheduling and placement uses external indices without comparing keys.

### Routing and moments

At a node of size $v$ with children of sizes $a,b$, the first direction chooses the child of size $a$ with probability $\alpha=a/(v-1)$. The conditional shuffle lemma applies also with unequal sizes. During $Lw$ a high sends a high. A low sends a high with probability $1/v$ and a low otherwise. A high emission retains the direction. A low emission separates the children and resets the direction with the original probabilities. These assertions use that a winning root is dominant and that on its removal the remaining child orders are disjoint. They hold given the child transcripts, including a sorted residual tree. The routing law above any terminal state therefore depends only on sizes, even when the formation and later visits are interleaved with comparisons in other subtrees.

Conditional on the incoming word $w$, each letter of $Lw$ reaches that child with marginal probability $\alpha$. If the parent word length is $R$ and the child length is $R'$, then $R'\le1+R$ and

$$
\mathbb E(R'\mid w)=\alpha(1+R),\qquad
\mathbb E((R')^j\mid w)\le(3/4)(1+R)^j\quad(j=1,2).
$$

Indeed both child proportions are at most $3/4$ throughout the ordinary part of this tree. Starting from the empty word, induction gives

$$
\mathbb E R\le3,\qquad \mathbb E R^2\le21.
\tag{4}
$$

If $H$ and $H'$ count highs in the two words, the very same marginal probabilities give

$$
\mathbb E H'=\alpha\left((1-1/v)\mathbb E H+(1+\mathbb E R)/v\right).
$$

With $j+1$ path edges left we have $v\ge512\cdot2^j$. Starting with no highs at the top, the bound $\mathbb E H\le2^{-(j+2)}$ propagates to $\mathbb E H'\le2^{-(j+1)}$ at either child. The entering word $W_i$ of a perfect side of depth $d_i\le j+1$ thus contains a high with probability at most $2^{-d_i}$. The residual sort and its visits have expected cost $O(1)$ by (4).

### Terminal prices on one side

Let $f(w)$ be a terminal visit and completion price on 511 keys, or any mixture of such prices. This includes flags. Appending one letter changes it by at most a fixed $L$, since only one visit and the change of completion are involved. The same $L$ works for every mixture. For a perfect side with $d$ ordinary levels let $F_d(w)$ be the expected **sum of the terminal prices alone** when all $2^d$ terminal positions use $f$ and the side receives $w$. In particular $F_0=f$. By routing the two child words, $F_d$ is the expected sum of their $F_{d-1}$ values. Appending a letter changes one terminal word by one letter, so it changes $F_d$ by at most $L$ for every $d$.
Use **one finite reference height** $u=s+1=k-8$. Every $d_i\le u$, and $N\le2^u$ since $BN\le n< B2^u$. Define the following two linear functions of the price $f$.

$$
a_f=F_u(\mathsf L)-F_u(\varnothing),\qquad c_f=2^{-u}F_u(\mathsf L).
$$

For any $0\le d\le u$ and any word $W$ obeying (4) with $\Pr(H\text{ occurs in }W)\le C2^{-d}$ we claim that

$$
|\mathbb E F_d(W)-2^d c_f-a_f(\mathbb E |W|-1)|\le (162+C)L(3/4)^d,\qquad |a_f|\le L.
\tag{5}
$$

We use $C=1$ for the detached sides. The estimate is uniform in the mixture and the choice of $u$.

To see why the dependence on length becomes affine, set $a_d(t)=F_d(L^{t+1})-F_d(L^t)$, where the $L$ in a word denotes a low. In processing $t+2$ lows at the top, including the vacant fill and the last appended low, the probability of any high emission is at most $(t+2)r_d$ with $r_d=1/(B2^d-1)$. In their absence the child choices are independent fair tosses. The child reached by the last letter has received $\operatorname{Bin}(t+1,1/2)$ earlier lows. Since the last difference always has absolute value at most $L$,

$$
\left|a_d(t)-\mathbb E a_{d-1}(\operatorname{Bin}(t+1,1/2))\right|
\le 2L(t+2)r_d\qquad(d\ge1).
$$

Let $D_d(t)=|a_d(t+1)-a_d(t)|$. Couple $J_t\sim\operatorname{Bin}(t+1,1/2)$ to $J_{t+1}$ by adding one fair bit. Since the bit changes the argument with probability one half,

$$
D_{d+1}(t)\le\tfrac12\mathbb E D_d(J_t)+2L(2t+5)r_{d+1}.
$$

Use $D_0(t)\le2L$, $r_{d+1}\le2^{-d}/512$ and $\mathbb E J_t=(t+1)/2$. Induction now gives

$$
D_d(t)\le L2^{-d}\left(2+\frac{14d+8t}{256}\right).
$$

Indeed the linear terms on the next row are $14d+4(t+1)+4t+10=14(d+1)+8t$. This same estimate gives a [faster tail for the coefficient](two-heights.md).

Put $q=3/4$. If $tq^d\le1$ and $i<t$, then $(i+1)2^{-d}\le q^d$. Also $(d+2)2^{-d}\le 2q^d$ by induction. The displayed bound thus gives $D_d(i)\le2Lq^d$. Sum to $t-1$ when $tq^d\le1$, and use $|a_d(t)-a_d(0)|\le2L$ otherwise. This gives $|a_d(t)-a_d(0)|\le2Ltq^d$ for every $t$. The binomial comparison at zero gives $|a_{d+1}(0)-a_d(0)|\le D_d(0)/2+4Lr_{d+1}\le2Lq^d$. Summing up to $u$ gives $|a_f-a_d(0)|\le8Lq^d$. The constant term also follows from the one-step calculation. A vacant fill at depth $d+1$ sends one letter, low except with probability $r_{d+1}$. Hence

$$
|F_{d+1}(\varnothing)-2F_d(\varnothing)-a_d(0)|\le 2Lr_{d+1}.
$$

Put $b_d=2^{-d}(F_d(\varnothing)+a_d(0))=2^{-d}F_d(\mathsf L)$. Then $|b_{d+1}-b_d|\le 3Lq^d/2^{d+1}$. Using $b_u=c_f$, summing the geometric series gives $|F_d(\varnothing)+a_d(0)-2^dc_f|\le3Lq^d$.

Summing the $t$ increments on a word of lows gives an error at most $(8t+2t^2)Lq^d$ relative to $F_d(\varnothing)+t a_f$. On any word $w$ of length $t$ with a high, the error is at most $2Lt$. Combining these bounds, using $11+8t+2t^2\le15+6t^2$, gives

$$
|F_d(w)-2^d c_f-a_f(t-1)|
 \le (15+6t^2)Lq^d+2Lt\,\mathbf 1_{\{w\text{ contains }\mathsf H\}}.
$$

If $\Pr(\mathsf H\text{ occurs})\le C2^{-d}$ then $2t\le t^2q^d+q^{-d}$ on the exceptional event. Since $2^{-d}\le q^{2d}$, (4) bounds the error in (5) by $(162+C)Lq^d$. The [Lean proof](../../../HeapBounds/TailTerminal.lean) checks this estimate for every terminal price with the given bound on one more letter and every finite word distribution satisfying the moment and high-probability hypotheses. For a single choice of coefficients valid simultaneously at all heights, one can also let $u$ tend to infinity. The geometric estimates show that both coefficients converge. The file verifies this version too.

### Placing the blocks

Conditional on formation, let $m_z$ be the multiplicity of terminal state $z$, including its flags. There are only finitely many states, since labels in a block may be replaced by their local positions. Write $f_z(w)=C(z,w)$. Assign

$$
\left\lfloor 2^{d_i}m_z/N\right\rfloor
$$

copies of $z$ to side $i$, then put the remaining copies in the free slots in any fixed order. The floors fit both the supplies and the side capacities. If there are $D$ possible states then fewer than $D$ slots per side need filling this way. Write $f_i$ for the mean price function on side $i$ after placement and $\bar f=\sum_z m_z f_z/N$.

All terminal positions within one side have the same marginal word law by symmetry, independently of the internal states. Thus the sum of their mean charges is $\mathbb E F_{d_i}(W_i)$ with $f=f_i$ in (5), conditional on formation. Both $c_f$ and $a_f$ are linear in mixtures by their finite definitions. Hence

$$
\sum_i 2^{d_i}c_{f_i}=Nc_{\bar f},\qquad
|a_{f_i}-a_{\bar f}|\le 2LD\,2^{-d_i}.
$$

Indeed the discrepancy in each cell exceeds $-1$ and its sum over the row vanishes, so the sum of the absolute discrepancies is at most $2D$. Each path formation sends one letter that eventually enters a side or the residual tree. Thus $\sum_i(\mathbb E|W_i|-1)=-\mathbb E |W_{\rm res}|$. For a child reached with $j+1$ edges left, $d_i\ge j$, hence $\sum_i(3/4)^{d_i}\le4$. Using $|\mathbb E|W_i|-1|\le2$, the sum of all terminal charges differs from $Nc_{\bar f}$ in expectation by at most

$$
3L+4(163+4D)L.
$$

This holds for each formation outcome. Averaging over formation gives a total mean $Nc_f+O(1)$, with $f=\mathbb E\bar f$. The deterministic placement requires no knowledge of any price.

### Ordinary work above the blocks

Inside a perfect side, the mean number of comparisons strictly above its terminals, given a word $w$, is

$$
U_d+d|w|+V_d\,\mathbf 1_{\{w\text{ ends in }H\}}.
$$

Section 5's direction count applies with the boundary at height eight. Specifically

$$
U_0=V_0=0,\qquad
U_d=2U_{d-1}+d+r_d V_{d-1},\qquad
V_d=(1-r_d)(1+V_{d-1}).
$$

Put $\lambda_d=(U_d+d+2)/2^d$. Since $0\le V_d\le d$,

$$
0\le\lambda_{d+1}-\lambda_d=\frac{r_{d+1} V_d}{2^{d+1}}\le\frac{d\,2^{-d}}{512\cdot 2^{d+1}}.
$$

Summing only to $u$ gives, with $\lambda=\lambda_u$,

$$
U_d=2^d\lambda-(d+2)+O((d+1)2^{-d}),\qquad 0\le d\le u.
\tag{6}
$$

The error is at most $(3/4)^d$. Indeed $(d+2)2^{-d}\le2(3/4)^d$ and the bound on the increment is at most $(3/4)^d/2^d-(3/4)^{d+1}/2^{d+1}$.

To relate the finite prices to the original coefficient, assign to each of the $N$ outputs its marginal continuation price under $u$ perfect ancestors. Include its share of ordinary work. Sum the exact regrouping identity through height eight. Replacing the expected input and role frequencies by their limits using (1) gives

$$
\mathbb E C_N+(N/2^u)\bigl(F_u(\varnothing)+U_u\bigr)=N B S_k+O(1).
$$

Indeed a perfect tree of height $k=8+u$ has $2^u$ terminal positions and ordinary cost $U_u$ above them. The coefficients of the finite tables per output are the same for every $N$, uniformly bounded in $u$ by the mean length estimate. Only a marginal continuation is assigned to each output, so no divisibility condition on $N$ is involved.

Now $2^u(c_f+\lambda)=F_u(\varnothing)+U_u+a_f+u+2$. The signed tail gives $u+4\le B2^u(\rho-S_k)\le u+18$. Since $N/2^u\le1$, the extra error in making both replacements is at most $L+16$. This proves

$$
\mathbb E C_N+N(c_f+\lambda)=NB\rho+O(1).
\tag{7}
$$

At each path node of size $v$, the same direction count as in Section 5 gives a local expectation $1+|w|+(1-1/v)\mathbf 1_{\{w\text{ ends in }H\}}$. This count is independent of the probability of choosing either child. The final-high terms on the path and on the sides together are $O(1)$ by the high probabilities above and $V_d\le d$.

It remains to add the terms $1+|w|$ on the path and $d_i|W_i|$ on the sides, and subtract the $d_i+2$ in (6). Let $A_j(x,t)$ be this sum in expectation for $j$ path edges left, with current fractional part $x$ and mean incoming length $t$. Thus $A_0=0$. At a node with $j+1$ edges left write $b=\lfloor 2x\rfloor$, $y=2x-b$ and $d=j+b$. The proportion routed to the side and the corresponding ratio of sizes increased by one are

$$
\alpha=\frac{512\cdot 2^j(1+b)-1}{1024\cdot 2^j(1+x)-2},\qquad
\bar\alpha=\frac{1+b}{2(1+x)}.
$$

The path child receives $t'=(1-\alpha)(1+t)$ letters in expectation. Hence

$$
A_{j+1}(x,t)=1+t+d\alpha(1+t)-(d+2)+A_j(y,t').
$$

We can price all letters together using one identity. Set $p(x)=2x/(1+x)$. Then $p(x)=\bar\alpha b+(1-\bar\alpha)p(y)$ and $g(x)=1+x-p(x)$. For $G_j(x)=\sum_{\ell<j}g(D^\ell x)$, $D(x)=2x-\lfloor2x\rfloor$, define

$$
E_j(x,t)=A_j(x,t)+G_j(x)-t(j+p(x))+x.
$$

Substitution gives the cancellation

$$
E_{j+1}(x,t)=E_j(y,t')+(1+t)(\alpha-\bar\alpha)(b-p(y)).
$$

Indeed $b+y=2x$. The last term is small. Since $1/3\le\bar\alpha\le2/3$, subtracting the two fractions gives $|\alpha-\bar\alpha|\le1/(1024\cdot2^j)$ and $1/4\le\alpha\le3/4$. Thus $0\le t\le3$ implies $0\le t'\le3$. Also $0\le p\le1$ and $3p(x)\le x+2$, so $|E_0(x,t)|=|x-tp(x)|\le2$. Induction now gives $|E_j|\le3-2^{-j}$.

In particular $A_s(x_0,0)$ is minus the sum in (3) up to a bounded term. Including the nine omitted digits, the absolute error of **this step** is at most 12. Indeed $E_s(x_0,0)-x_0$ lies between $-4$ and $3$, and those digits add between zero and nine. All work above the terminals consequently has mean $N\lambda+A_s(x_0,0)+O(1)$. Combining this with (7), the fixed placement and $BN=n-n_s$ proves (3).

### The sharp logarithmic range

For $0\le x<1$ put

$$
h(x)=
\begin{cases}
1/60-|x-1/3|/6,&x<1/2,\\[2pt]
\min\{(x-2/3)/24,-(x-2/3)/6\},&x\ge1/2.
\end{cases}
$$

The following pointwise bound telescopes along any orbit.

$$
g(x)-17/20+h(x)-h(D(x))\ge0.
\tag{8}
$$

On $[1/4,1/2)$ and $[1/2,3/4)$ use the tangent to the convex function $g$ at $1/3$ and $2/3$, respectively. The tangent version of the left side vanishes at the indicated point. Its slopes to the left and right there are $-1/24,1/24$ in the first interval and $-7/600,67/150$ in the second. On $[0,1/4)$ the left side decreases up to $1/6$ and then increases, since $g'(1/6)=-23/49$ and the added slopes are $-1/6,1/2$. Its minimum is $1/315$. On $[3/4,1)$ it increases from $181/5040$, since $g'(x)\ge17/49$ and the added slopes are at least $-1/4$. This proves (8).

The iterates start at $x_0$ and end after $k$ steps at zero. Since $h(0)=-7/180$, $h\le1/60$ and $g\le1$, the sum in (3) lies between $17k/20-1/18$ and $k$. The upper endpoint holds for $n=2^k-1$. For the lower endpoint choose $n+1=\lfloor 2^k(1+1/3)\rfloor$. Up to an error less than $2^{i-k}$, the $i$th iterate of $x_0$ alternates between $1/3$ and $2/3$, for $0\le i<k$. Indeed the dyadic truncation to $k$ digits leaves those first $k-i$ digits unchanged. The initial truncation error is at most $(2/3)2^{-k}$, as $2^k$ has remainder one or two modulo three. Since $|g'|\le1$ and the two values average $17/20$ starting with the smaller one, the sum is at most $17k/20+2/3$. Both limits claimed after (3) follow.

### Which sizes approach the two extremes?

Let $G$ be the sum in (3). Take the last $k$ bits of $m=n+1$, with initial zeros if necessary, and append a zero on the right. Among the resulting $k$ adjacent pairs write $F$ for the number of changes and $R=k-F$ for the number of repetitions. Then

$$
 \frac{3F}{20}\le k-G\le\frac F2,\qquad
 \frac R{315}-\frac1{18}\le G-\frac{17k}{20}\le\frac{3R}{20}.
 \tag{9}
$$

In particular the limiting saving per binary digit is $1$ precisely along sequences with $F=o(k)$, and $17/20$ precisely when $R=o(k)$. The upper bound on $G$ in (9) is attained for the all-zero string. A string with alternating bits ending in one has $R=0$ and hence $17k/20-1/18\le G\le17k/20$. The coefficient $3/20$ is sharp for both estimates in which it occurs.

To prove (9), a change means $1/4\le x<3/4$ for the current residue $x$. Put $f(x)=1$ there and $f(x)=0$ elsewhere. On a repetition the left side of (8) is at least $1/315$, by the outer two quarters in the tangent calculation. This proves the lower bound on $G$.

For the remaining estimates two elementary functions suffice. Put $p(0)=0$ and for $0<x<1$ let

$$
 p(x)=
 \begin{cases}
  1/60,&x<1/3,\\
  1/60+(x-1/3)/4,&1/3\le x<1/2,\\
  (2/3-x)/10,&1/2\le x<2/3,\\
  (x-2/3)/8,&2/3\le x.
 \end{cases}
$$

We have $g(x)+p(x)-p(D(x))\le1-3f(x)/20$. On the first quarter $p(D(x))\ge p(x)$. On the last quarter $p(x)-p(D(x))\le(1-x)/8\le1-g(x)$. On the two middle quarters the left side is convex between successive breakpoints. Its upper bounds at the endpoints, using the larger one-sided value when necessary, are

$$
\begin{array}{c|ccccc}
 x&1/4&1/3&1/2&2/3&3/4\text{ from the left}\\ \hline
 g+p-p\circ D&17/20&17/20&17/20&17/20&17/20-17/3360 .
\end{array}
$$

Here the value at $1/2$ itself uses $p(0)=0$. Thus $k-G\ge 3F/20$ by telescoping. This is also the upper bound on $G-17k/20$.

Finally put $q(x)=x-x^2/2$ for $x<1/2$ and $q(x)=(1-x)/2+1/16$ otherwise. Then $1-g(x)\le q(D(x))-q(x)+f(x)/2$. On the first quarter the slack is $x^2(1-3x)/(2(1+x))$, and on the last quarter $q(D(x))-q(x)=(1-x)/2$. For a change, $q(x)-q(D(x))\le5/16$ and $1-g(x)\le3/16$. The latter follows from $16x^2-13x+3>0$. Since $q(0)=0$ and $q\ge0$, summing proves (9).

## Reproduction and scope

Run `python3 -B check_second_order.py` here. The checks use exact fractions. They include the quotient identity, placement incidence and two computations of the expected travel distance. A third computation enumerates joint child words and counts the actual comparisons at the higher nodes. Another test starts from the ranks of both sorted children and the slots for a free insertion, checks the conditional interleaving law even given the local insertion ranks, and recovers the joint word law. The code also exercises the binomial and finite continuation estimates with nonlinear prices and verifies the eight affine pieces of the tangent argument.

The [Lean file](../../../HeapBounds/ShapeCost.lean) defines `ShapeCost.correction m k` using integer remainders, with $m=n+1$. The declaration `stability` gives all four inequalities in (9) for the adjacent bits. Its declarations `pointwise`, `halve`, `bounds`, `perfect` and `alternating` verify (8), the shift of each residue, both universal bounds, and the perfect and alternating witnesses. The [path proof](../../../HeapBounds/ShapePath.lean) verifies the integer volumes, the actual fraction sent to the detached side, the recurrence for $E_j$ and the bound 12 for the passage from $A_s$ to the digital sum. See the [edition instructions](README.md) for kernel replay. The [rate proof](../../../HeapBounds/PerfectCost.lean) verifies (1) for the perfect-size forecasts and the resulting second term for perfect programs. The [terminal proof](../../../HeapBounds/TailTerminal.lean) gives (5) with explicit constants under its moment hypotheses. The [routing model](../../../HeapBounds/ShapeRouting.lean) proves those hypotheses on each detached side, and [ShapeForest.lean](../../../HeapBounds/ShapeForest.lean) sums the ordinary and terminal estimates with the digital correction. The [allocation proof](../../../HeapBounds/ShapeAllocation.lean) supplies the exact margins and discrepancy for proportional placement.

The [finite transfer](../../../HeapBounds/ShapeTransfer.lean) uses $u=s+1$, averaging over an arbitrary finite law of the formation outcomes. In `ShapeTransfer.mean`, let $b$ bound the absolute error of the finite continuation including $C_N$ against $NB S_k$, and let $R$ be the mean residual price. For $D$ types, the absolute error in (3) in this model is at most

$$
b+|R|+24+3L+4(163+4D)L+(L+16)+2044 .
$$

The last allowance covers $\rho n_s$. The interpretation of the model by actual comparisons and the bound on $b$ for arbitrary populations use the paper proof. No assertion about the second term for the experimental array builder or for the optimum is made.

OpenAI ChatGPT and Codex did most of the research, proofs, checks and writing under the direction of Nikita Miropolskiy.
