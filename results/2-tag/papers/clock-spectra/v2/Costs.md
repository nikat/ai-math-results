# The exact worst-case length of a shortest clock program

29 December 2026 · Second edition. ChatGPT and Codex did most of the research work.

Fix an integer $L\ge 0$. Let $P_E=\varepsilon$ and let the two other right sides over $A,B,E$ have length at most $L$. Include the empty word. For every table and every realizable mask, minimize the length of the bounded initial word realizing that mask. Let $F(L)$ be the maximum of these minima. The definition measures initial length. The largest intermediate block can have a different length.

**Theorem.** With the bounded XOR interface of [ClockSpectra.md](ClockSpectra.md),
$$
F(L)=
\begin{cases}
1&L=0,\\
7&L=1,\\
9&L=2,\\
\max(19,2L-3)&L\ge3.
\end{cases}
$$
In particular the worst case stays at 19 for $3\le L\le 11$. There is no uniform bound independent of the rule lengths. The proof uses the recognition results in [Eraser.md](Eraser.md) and [Triangular.md](Triangular.md), including finite checks.

## 1. Exact reduction of length to suffix cost

For a given table let $d(u)$ be the least number of production tokens in a bounded product translating by $u$. Tokens denote the full productions, in order of application. Erasing indices may be deleted. Write $D(L)$ for the maximum finite $d(u)$ over the tables with cap $L$. The empty product has cost zero.

For any bit $a$ the exact minimum length for the full mask $au$ is
$$
\ell(au)=2d(u)+a.
$$
Indeed each stripe of any initial word must produce a bounded translation by $u$. The shorter stripe has length $\lfloor |w|/2\rfloor$, and $|w|$ has parity $a$. Conversely double each letter of a shortest product **index** word, leaving the two copies adjacent. Append one $E$ if $a=1$. Both stripes produce exactly the chosen product. Thus $F(L)=2D(L)+1$.

## 2. The exceptional cost nine

Take
$$
P_A=ABE,\qquad P_B=AEA,\qquad P_E=\varepsilon .
$$
For $R=g_{P_A},T=g_{P_B}$ the section recursions are $R=(R,T)_1$, $T=(RR,1)_1$. Here and below an index word in $A,B$ denotes a product of $R,T$, respectively, until the doubling step.

Consider $W=AABAAABAB$. Its first flip is one. Its two sections are $PQ$ and $Q$, where the following three products have zero first flip.

| Product | Section at zero | Section at one |
|---|---|---|
| $P=ABAABA$ | $J$ | $Q$ |
| $Q=BAABAA$ | $J$ | $P$ |
| $J=AABAAB$ | $P$ | $Q$ |

The three products stay within this list, hence act identically on all inputs, with bounded token counts. Therefore $W$ translates by $\delta$. Doubling gives the initial word **AAAABBAAAAAABBAABB** with mask $010^\infty$. Its reachable physical blocks have maximum length 36.

For sharpness, compute both production permutations on the 64 strings of six bits. Among all $1+2+\cdots+2^9=1023$ binary index words through length nine, exactly $AABAAABAB$ and its reverse $BABAAABAA$ act by the pulse on these inputs. Thus every exact pulse needs at least nine tokens. Run `python3 check_length18.py` for the [six-bit exclusion](check_length18.py) by physical sweeps. It also closes the reachable pairs of physical block and remaining mask for all four interleavings of the two products, verifying every future bit.

| Shortest initial word for $010^\infty$ | Reachable pairs | Largest block |
|---|---:|---:|
| AAAABBAAAAAABBAABB | 10 | 36 |
| ABAABBAAAAAABBAABA | 13 | 36 |
| BAAABBAAAAAABBAAAB | 13 | 36 |
| BBAABBAAAAAABBAAAA | 10 | 36 |

These are all shortest words. Each stripe has length nine, so neither can waste a position on $E$. Each must be one of the two six-bit hits. This proves $d(\delta)=9$ here, with exact minimum lengths 18 for $010^\infty$ and 19 for $110^\infty$. It follows that $D(L)\ge9$ for all $L\ge3$.

For comparison, the [complete survey](resolved.txt) counts the following pairs of a labelled table with cap three and a **nonzero** realized suffix. For each minimum the code finds a closed witness and excludes every shorter candidate by a wrong flip in its first six bits.

| Minimum product cost | 1 | 2 | 3 | 4 | 5–8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| Table–suffix pairs | 582 | 102 | 78 | 24 | 0 | 4 |

## 3. Bounded costs outside one triangular family

We record why the cost does not increase with arbitrary eraser placements or arbitrary multiplicities in most families. Pruning cannot affect a minimum because each deleted letter is unbounded. The products used below contain only bounded blocks.

* When at most one other letter remains, every nonzero suffix has a single-token witness. Even production lengths throughout give only the zero suffix.
* For a strictly subcritical coupled pair, [check_eraser.py](check_eraser.py) checks individual generators for the suffix space and their sum at cost at most five in the 32 normalized tables from [Recognition.md](Recognition.md). Reducing adjacent erasers preserves the two ordered stripes of productive indices and the root flip, so the same index words work before reduction.
* For a strictly subcritical triangular pair with a self-copy, a nonzero suffix, when possible, is the pulse from a single token. With no self-copies the lower action $T$ is trivial or $\delta$. The upper token $R$ has sections that are powers of $T$. When the section parities differ and $T=\delta$, choose $R$ or $RT$ to flip the root, then square it to realize $0\delta$. Including one more $T$ costs at most five. With equal section actions the two tokens already translate, and their span costs at most two.
* For the critical coupled pairs, [Eraser.md](Eraser.md) reduces the problem to 388 ordered stripe profiles and proves the exclusion criteria. For all profiles with a nonzero suffix, [check_eraser.py](check_eraser.py) matches the upper space to a span of bounded witnesses and verifies a cost at most nine **for every sum** by concatenating witnesses and checking the resulting physical programs.
* For a critical sink or disconnected pair, Sections 2–3 of [Triangular.md](Triangular.md) give a bound of five by the same square and optional extra token, or by using the translating tokens directly. A source keeping one copy of itself adds no new suffix.
* For a critical source above a terminal rule, Section 4 there uses the individual tokens or $R T^{1-r} R$ together with $T$. This costs at most four per suffix including sums. In Section 5 one token suffices whenever a nonzero suffix exists.
* In Section 6.2 there, with the two source copies in the same stripe, a nonzero suffix requires $|d+3e|=1$ in the notation of that section. Here $d+3e=M+2v+z-(z\oplus r)$, where $M$ counts the lower indices in the source rule. Hence $M\le2$. The witness has cost $M+1\le3$.

The remaining family is a source with two copies in opposite stripes above a rule of odd length with one copy of its own index.

## 4. A family with linear cost

Use $X,Y$ for the upper and lower letters. Normalize the lower token $T$ to ordinary addition of one on least-significant-bit-first streams by complementing all bits if necessary. This preserves every XOR mask and the number of tokens. The upper token $R$ has flip $r$ and sections $T^{l_i} R T^{u_i}$ on inputs $i=0,1$. Write $M=l_0+l_1+u_0+u_1$. By [Triangular.md, Section 6.1](Triangular.md), the only possible nonzero suffix is $\omega=1^\infty$, and it occurs exactly when the slope of $R$ is $-1$. In that case
$$
R(n)=b-n,\qquad b=-r+2(l_0-u_0),\qquad
l_1-u_1=l_0-u_0+1-r .
$$

A product for $\omega$ must have odd $R$ count because its ordinary action is $n\mapsto-1-n$. With an odd number of equal reflections their intercepts contribute exactly $b$. Each $T$ contributes $+1$ or $-1$ depending on the remaining reflection count. We need at least $|b+1|$ copies of $T$. This is attained by $T^i R T^j$ with $j-i=-1-b$ and one of $i,j$ zero. Thus
$$
d(\omega)=1+|b+1|=1+|l_0+l_1-u_0-u_1|\le 1+M.
$$
The last relation on the stripe counts gives $M\equiv1-r\pmod2$. Since the source has two copies of $X$ and length of parity $r$, it must contain an odd number of erasers. Hence $M\le L-3$ and this cost is at most $L-2$.

For every $L\ge3$ set $M=L-3$, take $P_Y=EYE$ and put
$$
P_X=
\begin{cases}
Y^M XXE& M\text{ even},\\
EY^M XX& M\text{ odd}.
\end{cases}
$$
The two $X$ copies are in opposite stripes. Both right counts vanish, and $l_1-l_0=1-r$. Thus $R(n)=M-1-n$ and $d(\omega)=M+1=L-2$. The initial word $Y^{2M}XXE$ realizes $1^\infty$ at length $2L-3$. The argument using signed contributions proves minimality even among products with arbitrarily many reflections.

Together with the nine-token example and Section 3 this proves $D(L)=\max(9,L-2)$ for $L\ge3$.

## 5. Small caps and verification scope

Run `python3 survey_eraser.py` for the [small-cap calculation](survey_eraser.py). The 40 right sides of length at most three give 1,600 ordered pairs. For each pair the eraser theorem supplies the exact list of attainable suffixes. For every nonzero suffix, the survey enumerates index words by length, rejecting candidates that fail on at least one six-bit input. The first surviving word is certified by finite closure on all future inputs. Failure of that certificate would stop the check. Taking maxima over all pairs satisfying each cap gives
$$
(D(0),D(1),D(2),D(3))=(0,3,4,9).
$$
The comparison with the earlier interval procedure is a separate regression. For cap zero every production is empty. Two examples explain the lower bounds at caps one and two.

* For $P_A=B,P_B=E$ both tokens flip the root. The suffix $110^\infty$ needs odd cost and neither single token works. The product $AAB$ works.
* For $P_A=E,P_B=AE$, the first token is $\delta$ and the second has root zero and sections $\delta,1$. The suffix $010^\infty$ needs even counts of both tokens by its root and by summing the two section flips. At cost below four only the empty product or a square is possible, all trivial. The product $ABAB$ works.

Use Python 3.10 or later with assertions enabled. [Complete, Section 5](Complete.md#5-reproduction-and-scope-of-the-checks) lists the proof calculations, including `check_subcritical.py` and `check_eraser.py` for Section 3. The bounds for arbitrary caps use the reductions above.
