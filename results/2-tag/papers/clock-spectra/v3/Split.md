# The alternating Gray-code obstruction for split source pairs

We continue [ps_equal.md, Section 3](ps_equal.md), treating the remaining nonaffine split case. The physical letters $A,B$ have rules containing one copy of each in opposite stripes, $P_C=C$, and $p=|P_A|-2$, $q=|P_B|-2$ have opposite parities. All inputs and outputs are in complemented coordinates. Thus $T=h_C$ adds one. ChatGPT and Codex did most of the research work.

Use $i,j,a,b,D,e,\lambda$ from that note, and put
$$
K=2(D+p-q)+3e.
$$
We assume $e\ne0$, $\lambda\ne-1$ and $1+v_2(e)=1+v_2(\lambda+1)$. In particular $4\mid e$, since $\lambda\equiv-1\pmod4$. Every identity containing an odd number of production tokens has $2m$ source tokens with $m$ odd by the slope test. The only possible classes in this case are I and II.

**Theorem.** An odd-length identity requires $K=0$. If the pulse exists, every positive token identity with $n_A,n_B$ source counts has token length $(q+1)n_A+(p+1)n_B$. In particular the pulse also requires $\gcd(p+1,q+1)=1$.

## 1. Trajectories of a cyclic product

Take an odd-length positive token identity and start it at a source token by cyclic rotation. Token actions are invertible, so the rotated product is still an identity. Index its $2m$ source factors cyclically by $r=0,\ldots,2m-1$. Let $X_r,Y_r$ be their local input and output streams read as 2-adic integers. Then $X_{r+1}=Y_r+c_r$ where $c_r$ is the intervening number of copies of $T$. This includes the last gap.

Follow the unique active source child at each sweep of factor $r$. Denote its label by $z_{r,n}$, with zero for $A$ and one for $B$, starting with the given token $z_{r,0}$. The local inputs $X_r$ are invertible binary-tree functions of $X_0$. Each local input bit can choose either child bijectively. Hence each label stream
$$
P_r=\sum_{n\ge0}2^n z_{r,n+1}
$$
is itself an invertible binary-tree function of $X_0$. We use the bits of $P_0$ as the independent input below. Define
$$
G_r=\sum_{n\ge0}2^n (z_{r,n+1}\oplus z_{r,n}).
$$
The trajectory equations of [ps_equal.md, Section 3.3](ps_equal.md) give
$$
X_r=i-1-(j-i+e/2)z_{r,0}-(D+3e/2)P_r+(e/2)G_r,
\qquad
Y_r=X_r-p+(q-p)(z_{r,0}+2P_r).
$$
The sum of $Y_r-X_r$ is fixed by the gaps, so $\sum_r P_r$ is constant. The alternating sum of $Y_r+X_r$ is likewise fixed since the number of factors is even. Consequently $\sum_r(-1)^r(eG_r-KP_r)$ is constant.

At step $n$ write the three integer digits
$$
A_n=\sum_r z_{r,n+1}-m,\qquad
L_n=\sum_r(-1)^r z_{r,n+1},\qquad
W_n=\sum_r(-1)^r(z_{r,n+1}\oplus z_{r,n}).
$$
The series $\sum 2^n A_n$ and $\sum 2^n B_n$ are independent of the input, where $B_n=W_n-\kappa L_n$ and $\kappa=K/e$. The 2-adic integer $\kappa$ is even since $K=D(\lambda+1)+3e$ and $v_2(e)=v_2(\lambda+1)$. Each of the three digits changes sign if we change the current input bit with the past fixed. So does $B_n$. At every depth the source labels form the corresponding section product with shifts interleaved. This product is an identity with the same number of sources. By the slope parity argument in Section 3.2 of the previous note its $B$ count is congruent to $m$ modulo two. Hence $A_n$ is even and $L_n$ odd throughout.

## 2. The sibling identity

At any vertex of the input tree the current digit has two opposite possible values. Use the choice zero as its representative. For a vertex $v$ of depth $n\ge1$, let $v^*$ be its sibling. We claim
$$
W_v=\pm A_{v^*}.
$$
For the calculation hold inputs before step $n-1$ fixed. Compare the two continuations with the bit at $n-1$ set to zero or one, and with the bit at $n$ set to zero in both. In local trajectory coordinates, the next pair of bits at factor $r$ differs between these continuations by $(-1)^r$ modulo four.

Here is the justification for this last assertion. At the chosen depth, every source factor has an action of the form $T^l h_j T^u$ with shifts around a single source token. It has slope $-1$ modulo four by the affine approximation. Thus the local input to source $r$ has slope $(-1)^r$ relative to the local input to source zero. Removing preceding shifts within a factor only changes the additive constant. From the trajectory formula before Gray coding, the two future child bits of every factor have slope $-D^{-1}$ relative to its own local input modulo four, since $4\mid e$. This common slope cancels when using $P_0$ as input. All past-dependent intercepts remain fixed in this comparison.

On the first continuation let $u_r=z_{r,n}$ and $v_r=z_{r,n+1}$. The integer $u_r+2v_r$ therefore increases by one modulo four for even $r$, and decreases by one for odd $r$. Its new high bit is $v_r\oplus u_r$ for even $r$, and $1-(v_r\oplus u_r)$ for odd $r$. The new total count minus $m$ is exactly $W_v$. Interchanging the continuations gives the other sign. This proves the claim.

## 3. Indefinite lifting of divisibility

Suppose all $A_v$ at depths at least one, and also $\kappa$, are divisible by $2^l$ in the 2-adic integers. This holds for $l=0$. The sibling identity implies the same divisibility for all $W_v,B_v$ at those depths. Write $a_v,b_v,c$ for the residues modulo two of $A_v/2^l,B_v/2^l,\kappa/2^l$.

For either digit series the future sum at a vertex is independent of the continuation because the whole series is constant. If the current digit is $D_v$ for input zero and $-D_v$ for input one, writing the residual sums $S$ from that vertex onward gives
$$
D_v+2S_{v0}=-D_v+2S_{v1}.
$$
Thus $D_v=S_{v1}-S_{v0}$. After division by $2^l$ the two child sums reduce modulo two to their first digits. We obtain
$$
a_v=a_{v0}+a_{v1},\qquad b_v=b_{v0}+b_{v1}.
$$
By the sibling identity and oddness of $L_v$, we have $b_v=a_{v^*}+c$. Applying this to both children shows $b_v=a_v$ everywhere at depths at least one. It follows that $a_{v0}+a_{v1}=c$ and hence $a_v=c$ everywhere there. The same recursion now gives $c=c+c=0$.

This proves the induction step. Thus $\kappa=0$ and all $A_v$ at depth at least one vanish. In particular $K=0$ is necessary.

## 4. Lengths of identities

Every descendant of the original product at depth at least two has exactly $m$ copies of each source token. Put $N=p+q+2$. From that depth onward, if its token length is $n$ then both successors have token length $(n+mN)/2$. Iteration through arbitrarily many integral lengths forces $n=mN$.

The two first sections have the same token length. Their $B$ counts sum to $2m$. Both have children of length $mN$, so their $B$ counts coincide because $p\ne q$. Hence the first sections already have balanced counts and length $mN$. Expanding the initial identity of token length $n$ gives physical length
$$
n+(1+p)n_A+(1+q)n_B=2mN=(p+q+2)(n_A+n_B).
$$
This yields the claimed token-length formula. If an odd identity exists, appending it to any even identity and subtracting lengths proves the same formula for every positive identity. A pulse requires identity products of consecutive token lengths. The gcd condition follows.

The sufficiency argument for $K=0$ is in [sink_inverse.md, Sections 1 and 2](sink_inverse.md) and [KModule.md](KModule.md). No upper bound on the length of a positive identity was used here.
