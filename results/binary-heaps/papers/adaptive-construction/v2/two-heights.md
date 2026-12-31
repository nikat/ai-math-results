# A shorter height tail from two consecutive sums

The [manuscript](main.tex) uses just one height and a signed estimate of its remaining tail. Here is a stronger estimate for the **same** eight-term sum $S_K$. For every $K\ge9$ put

$$
H_K=2S_K-S_{K-1}+2^{-K}.
$$

Then

$$
|\rho-H_K|\le 128(K+32)4^{-K}.
\tag{1}
$$

The calculation uses only the cost of one extra letter at heights five through eight. It does not assume that the frequencies of states in a finite heap have already reached their limits.

## The eight prices as one price at height eight

For a price $f$ on words at height $j$ let $R_{j,d}f$ be its marginal price after $d$ ordinary parents, as a function of their incoming word. Thus $R_{j,d}f(\varnothing)$ uses the word distribution $\pi_{j,j+d}$ of Section 5. If appending one letter changes $f$ by at most $L$, the bound for $R_{j,d}f$ is $L/2^d$. Couple the two histories up to the new letter. It reaches one of the $2^d$ symmetric terminal positions. This is the published lemma `Lipschitz.iter_bound`.

For each of the eight terms, take its continuation price $f_i$, its multiplier $b_i$ and its height $j_i$. For the ordinary price these are the visit and completion price under $\mu_5$, $1/64$ and 5. For the seven switches take the conditional differences with multipliers as in Section 6.1, including acceptance. The formation charge through height five and the ordinary costs above height five remain separate. Define

$$
f=\sum_i b_i R_{j_i,8-j_i} f_i,\qquad
S_K=B_{63}/64+\frac{A_{K-5}}{2^{K+1}}+R_{8,K-8}f(\varnothing).
\tag{2}
$$

The second identity follows by routing first to height eight. For the ordinary price the bound for one extra letter is 11. For a switch it is $V_j+s$ as in Section 6.1. The sum of the latter bounds multiplied by $b_i 2^{j_i+1}$ is less than one. Thus $f$ has one-letter bound $L=12/512=3/128$.

## The change of two successive increments

Write $F_d=2^d R_{8,d}f$, $a_d(t)=F_d(\mathsf L^{t+1})-F_d(\mathsf L^t)$ and $r_{d+1}=1/(512\cdot2^{d+1}-1)$. The binomial comparison in Section 4 of the [supplement](supplement.tex) gives, for $J_t\sim\operatorname{Bin}(t+1,1/2)$,

$$
|a_{d+1}(t)-\mathbb E a_d(J_t)|\le2L(t+2)r_{d+1}.
$$

Indeed the exceptional event of at least one high emission in the $t+2$ steps has probability at most $(t+2)r_{d+1}$. On its complement the child choices are independent fair tosses. The last letter changes the price by at most $L$ on either event.

Let $D_d(t)=|a_d(t+1)-a_d(t)|$. Couple $J_{t+1}$ to $J_t$ by adding one fair bit. This gives the factor one half in

$$
D_{d+1}(t)\le \tfrac12\mathbb E D_d(J_t)+2L(2t+5)r_{d+1}.
$$

Since $D_0(t)\le2L$, $r_{d+1}\le2^{-d}/512$ and $\mathbb E J_t=(t+1)/2$, induction gives

$$
 D_d(t)\le L2^{-d}\left(2+\frac{14d+8t}{256}\right).
\tag{3}
$$

In units of $L2^{-d-1}/256$, the linear part gains $4(t+1)$ from the mean and at most $4t+10$ from the error. Their sum is $14+8t$.

Set $e_d=F_{d+1}(\varnothing)-2F_d(\varnothing)$. A vacant fill sends one letter, low except with probability $r_{d+1}$, so $|e_d-a_d(0)|\le2Lr_{d+1}$. The binomial comparison at $t=0$ and (3) imply

$$
\begin{aligned}
|a_{d+1}(0)-a_d(0)|
  &\le\tfrac12D_d(0)+4Lr_{d+1}
   \le L2^{-d}\left(1+\frac{7d+2}{256}\right),\\
|e_{d+1}-e_d|
  &\le L2^{-d}\left(1+\frac{7d+4}{256}\right).
\end{aligned}
$$

## Cancellation

Let $d=K-8\ge1$. In $H_{K+1}-H_K$ the contribution of the last term in (2) is $2^{-d}(e_d-e_{d-1})$. Its absolute value is at most

$$
2 L4^{-d}\left(1+\frac{7d-3}{256}\right)=(2364+84K)4^{-K}.
$$

The ordinary navigation increment in units of $2^{-K-1}$ is $K-5+B^*_{K-6}/M_K$. The linear term disappears from $H_{K+1}-H_K$ thanks to the added $2^{-K}$. Each of $B^*_{K-6}/M_K$ and $B^*_{K-5}/M_{K+1}$ lies between zero and $K2^{-K}$. Thus

$$
|H_{K+1}-H_K|\le(2364+85K)4^{-K}
\le128(K+32)4^{-K}-128(K+33)4^{-K-1}.
$$

Sum the telescoping bound and use $H_K\to\rho$ to get (1).

## The constant term of the limiting sum

Write $g_K=2^{K+1}(\rho-S_K)-K$ for $K\ge8$. The signed tail in Section 6 gives $-4\le g_K\le10$. There is a constant $\beta\in[-4,10]$ such that

$$
 |g_K-\beta|\le\frac{128(K+34)}{2^K}.
 \tag{4}
$$

Indeed $g_{K+1}-g_K=2^{K+1}(\rho-H_{K+1})$. By (1) its absolute value is at most $128(K+33)2^{-K-1}$, exactly the difference of the right sides in (4) at $K$ and $K+1$. Summing proves convergence and the bound.

The same two finite sums also locate $\beta$. Replace $\rho$ by $H_K$ in $g_K$ and use (1) and (4). For $K\ge9$,

$$
 \left|\beta-\left(2^{K+1}(S_K-S_{K-1})-K+2\right)\right|
 \le\frac{128(3K+98)}{2^K}.
 \tag{5}
$$

Thus $2^{K+1}S_K=\rho\,2^{K+1}-K-\beta+O(K2^{-K})$. This expansion is for the limiting frequencies. For the actual program the [bounded error](second-order.md) from finite inventories remains. Its convergence to a constant is open here.

## Verification status

The [Lean proof](../../../HeapBounds/TwoHeights.lean) of `HeapBounds.TwoHeights.accelerated` verifies (1) with no hypotheses on the prices or the construction. It uses the [binomial comparison](../../../HeapBounds/TailTerminal.lean) and the [amortized one-letter bounds](../../../HeapBounds/ShortGrid.lean) for the published source. Kernel replay also checked the specializations `at50` and `at64`. The [proof of `TwoHeights.constant_term`](../../../HeapBounds/TailOffset.lean) gives (4) and (5). Computing the two exact finite sums at the chosen heights is a separate rational calculation. The [rational calculation](check_tail.py) reuses the local prices and the independent routing calculations from [check_v2.py](check_v2.py). Here are the outward-rounded bounds after applying (1) to the unrounded finite sums.

| $K$ | Scale | Lower integer | Upper integer |
| --- | ---: | ---: | ---: |
| 26 | $10^{19}$ | 15189763059132343814 | 15189763059165312998 |
| 28 | $10^{19}$ | 15189763059147754279 | 15189763059149885908 |
| 50 | $10^{30}$ | 1518976305914881949016302309314 | 1518976305914881949016302325875 |
| 64 | $10^{38}$ | 151897630591488194901630231758787726391 | 151897630591488194901630231758787733615 |

For $\beta$, formula (5) gives the following separate integer bounds.

| $K$ | Scale | Lower integer | Upper integer |
| --- | ---: | ---: | ---: |
| 26 | $10^{3}$ | 3019 | 3021 |
| 28 | $10^{4}$ | 30197 | 30200 |
| 50 | $10^{11}$ | 301983328965 | 301983328971 |
| 64 | $10^{15}$ | 3019833289680764 | 3019833289680769 |

Divide each integer by its scale. Heights 25 and 26 alone suffice for the interval in the first edition. Heights 27 and 28 suffice for the improved upper rate $1.518976305915$. Run `python3 -B check_tail.py --height K` with `K` replaced by the last height in each row. The small runs do not use any height-50 data. The script checks the step bound at the preceding height as well.

OpenAI ChatGPT and Codex did most of the research, proofs, calculations and writing under the direction of Nikita Miropolskiy.
