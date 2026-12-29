# A finite bound on the central relator in the inverse case

Continue [KModule.md](KModule.md), retaining the notation of that note. ChatGPT and Codex did most of the research work.

**Proposition.** Put $r=J=h t^{-m}$, $s=X=h t^m$, $a=r^{-1}s=t^{2m}$, and $n=|k|/\gcd(k,2m)$. Use these as operators on $M$. Then
$$
4n^2 z=0,\qquad z=2(r^2-1)e.
$$
In particular if $\gcd(n,L_0)=1$, where $L_0=p+q+2$ is the length of the positive identity in [sink_inverse.md](sink_inverse.md), the necessary condition $\gcd(p+1,q+1)=1$ suffices for class II. In fact Section 3 of the preceding note then gives an integral signed length $-64mn^2(q+1)/k$ coprime to the odd integer $L_0$. Here both $m=L_0-2(q+1)$ and $q+1$ are coprime to $L_0$.

## 1. A relation supported on one half

The word
$$
Y=[t^k,D]=R\,\operatorname{Ad}_{h t^k} R
$$
is supported on the same half as $D$ since $t^k$ fixes the root. For any word $w$ flipping the root, $[\operatorname{Ad}_w D,Y]$ is therefore a true relator. Lift the indicated factorization of $Y$ into two conjugates of $R$ and use the same factorization conjugated by $\operatorname{Ad}_w D$ in the first half of the commutator. The lift is
$$
[L(\operatorname{Ad}_w D),\,B\operatorname{Ad}_{L(h t^k)} B].
$$
It has zero exponents and signed area $16m$ because the two entries have exponent pairs $(2,-2m)$ and $(4,0)$. Its image in $Q$ thus equals the image of $f$ from Section 3 of [KModule.md](KModule.md). This gives
$$
(A-1)(1+r)e=z
$$
for every $S$-conjugate $A$ of $r^2$. Indeed $A=\operatorname{Ad}_{L(w)}r^2$ and we may replace an even $w$ by $wh$ without changing $A$. We also used $L(D)=r^2$ in $Q$ and $L(h t^k)=r t^{2k}$, with $t^k$ acting trivially on $M$.

Conjugating by $h$ fixes $e,z$ and replaces $r$ by $s^{-1}$ on $M$. As $S$ is normal, the resulting identities hold for all $S$-conjugates of $s^{-2}$. If $B'$ is a conjugate of $s^2$, then $(B')^{-1}-1=-(B'-1)$ as an operator by the square-zero ideal calculation of [KModule.md](KModule.md). Multiplying on the left by $s$ and varying the conjugate thus gives
$$
(B'-1)(1+s)e=-z.
$$

## 2. A common sum of operators

The following computation takes place in the ring of endomorphisms of $M$. Put
$$
P_i=\operatorname{Ad}_{a^{-i}}(r^2-1),\qquad
Q_i=\operatorname{Ad}_{a^{-i}}(s^2-1),\qquad
P=\sum_{i=0}^{n-1}P_i,\quad Q_*=\sum_{i=0}^{n-1}Q_i .
$$
Indices are cyclic since $a^n=1$ as an operator. Products of two $P$ terms or two $Q$ terms vanish, as does every product of three terms by Section 4 of [KModule.md](KModule.md). Denote the additive ring commutator by $\{Y,Z\}=YZ-ZY$.

Set $W=r^{-2}s^2$. The identities
$$
r^{-1} a r=W a^{-1},\qquad s^{-1} a s=a^{-1} W
$$
follow from $a=r^{-1}s$. Expanding $(W a^{-1})^n=1$ gives the ordered product
$$
\prod_{i=0}^{n-1}(1-P_i)(1+Q_i)=1.
$$
It implies $P-Q_*$ is quadratic in the terms. Multiplying from either side by a single term gives $P_iQ_*=Q_*P_i=P Q_i=Q_i P=0$. Expanding the product and using $P Q_*=0$ now yields
$$
P-Q_*=-\sum_{i\le j}P_iQ_j-\sum_{i<j}Q_iP_j
=\sum_{i>j}\{P_i,Q_j\}.
$$

To conjugate $P$ by $r^{-1}$, sum the conjugates of $\operatorname{Ad}_{a^i}(r^2-1)$ over $0\le i<n$. Since $r^{-1}a^i r=(W a^{-1})^i$, the conjugator is a product of the first $i$ factors of the preceding ordered product followed by $a^{-i}$. Only the linear $Q_j$ terms of this product can modify $P_i$ under conjugation. Similarly $s^{-1}a^i s=(a^{-1}W)^i$ uses the factors numbered $1$ through $i$. Therefore
$$
\begin{aligned}
\operatorname{Ad}_{r^{-1}}P-P&=-\sum_{0\le j<i<n}\{P_i,Q_j\},\\
\operatorname{Ad}_{s^{-1}}Q_*-Q_*&=-\sum_{1\le j\le i<n}\{P_j,Q_i\}.
\end{aligned}
$$
The first right hand side is $Q_*-P$. The second is $P-Q_*$ because the sum of $\{P_j,Q_i\}$ over all pairs vanishes, and the terms with $j=0$ sum to zero as well. Consequently
$$
\operatorname{Ad}_{r^{-1}}P=Q_*,\quad
\operatorname{Ad}_{s^{-1}}Q_*=P,\qquad
C=P+Q_*=P+\operatorname{Ad}_{r^{-1}}P=Q_*+\operatorname{Ad}_{s^{-1}}Q_* .
$$
This common sum commutes with both $r$ and $s$ because $r^2$ commutes with $P$ and $s^2$ with $Q_*$.

## 3. The bound

Apply Section 1 to the two expressions for $C$. Each is a sum of $2n$ conjugates of the appropriate difference, so
$$
(1+r)Ce=2nz,\qquad (1+s)Ce=-2nz.
$$
Subtract and multiply by $r^{-1}$. Since $z$ is central, this gives $(1-a)Ce=4nz$. Multiplying by $1+a+\cdots+a^{n-1}$ gives $4n^2z=0$, as claimed.
