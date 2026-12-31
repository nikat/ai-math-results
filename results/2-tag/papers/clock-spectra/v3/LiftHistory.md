# Earlier proof of the exceptional case by two lifts

The following optional argument retains the second edition's numbering. It explains the historical output of [irr_lift_check.py](irr_lift_check.py). Sections 1–6 are in [the irreducible appendix](irr_proof.md). Its current Section 7 proves the same conclusion by a direct positive word. ChatGPT and Codex did most of the research work.

## 7. Two lifts for the pair $AB,C,BAAB$

These rules and their simultaneous reversal give **class II**. The four-bit production group has exactly the translation masks $0,8$, with earliest bit least significant. The second one has no continuation, so only the first bit of a full mask can be nonzero. We prove the pulse exists by constructing identity lengths of gcd one. The [free-word check](irr_lift_check.py) verifies the prefix computation, the first lift, the auxiliary centers and the charges of the doubled word. Section 7.3 supplies the existence proof for the second lift.

### 7.1. Signed words and the first relations

The token recursions, with flip as subscript, are
$$
A=(A,B)_0,\qquad B=(C,1)_1,\qquad C=(BA,AB)_0 .
$$
The five rotations of $CBABA$ have zero flip and both sections among those rotations. They are bounded identities. Each token therefore occurs in a bounded word, so all positive products are bounded. We have $C=(BA)^{-2}$. A signed word in $A,B$ giving the identity yields a positive identity by replacing $A^{-1}$ by $CBAB$ and $B^{-1}$ by $ABAC$. Modulo five its resulting length equals the sum of its two signed exponents. It suffices to find a signed relation for which this sum is nonzero modulo five.

Work in the free group $F$ on $A,B$, substituting $C=(BA)^{-2}$ in the section recursion. A true relation means a free word with identity stream action. Keep the same product convention throughout. Write $\operatorname{Ad}_g t=g t g^{-1}$ and $[g,t]=(\operatorname{Ad}_g t)t^{-1}$. Put
$$
D=BA,\qquad K=D^2,\qquad R=[B,K],\qquad J=K^{-1}B^{-1}D^{-1},
\qquad W=K B^{-2}K,\qquad V=\operatorname{Ad}_B W .
$$
Both $V,W$ fix the root. Their section pairs as free words are
$$
W=(1,\operatorname{Ad}_{B^{-1}D^{-1}}R),\qquad V=(\operatorname{Ad}_J R,1).
$$
They act on disjoint halves of the tree. Thus $[V,\operatorname{Ad}_h W]$ is a true relation whenever $h$ fixes the root, including $h=1$.

For $f\in F$ let $e(f)=(a(f),b(f))$ be its exponent vector. Define a signed area $c$ by $c=0$ on single signed letters and
$$
c(fg)=c(f)+c(g)+\det(e(f),e(g)).
$$
Bilinearity gives associativity and canceling inverse letters leaves $c$ unchanged. In particular $c(\operatorname{Ad}_h f)=c(f)+2\det(e(h),e(f))$, and $c([h,f])=2\det(e(h),e(f))$. Consequently $c$ is additive on zero-exponent words and invariant there under conjugation. We have $e(V)=e(W)=(4,2)$ and $e(R)=0$, $c(R)=-4$.

### 7.2. Lifting relators

Let $L$ be the free substitution $L(A)=A$, $L(B)=B^{-1}AB$. Both images fix the root and their zero sections are $A$ and $B$, respectively. Hence $L(u)|_0=u$ for all $u$. Put $V_0=\operatorname{Ad}_{L(J^{-1})}V$. This word has sections $(R,1)$ and zero flip. Thus for any decomposition
$$
t=\prod_j \operatorname{Ad}_{u_j} R^{\epsilon_j},\qquad \epsilon_j\in\{-1,1\},
$$
a word with sections $(t,1)$ and zero flip is
$$
\widehat t=\prod_j \operatorname{Ad}_{L(u_j)} V_0^{\epsilon_j}.
$$
This need not be independent of the decomposition. Whenever $t$ is a true relation, so is the constructed lift. Its exponent vector equals $(4,2)\sum_j\epsilon_j$, and $c(t)=-4\sum_j\epsilon_j$.

For the first lift take $t=[V,W]$. Write $K_i=\operatorname{Ad}_{B^i}K$. Its decomposition uses four factors as follows.

| $j$ | $u_j$ | $\epsilon_j$ | $a(L(u_j))$ |
|---|---|---:|---:|
| 1 | $1$ | $1$ | 0 |
| 2 | $K_0 B^{-2}$ | $1$ | 2 |
| 3 | $K_0 K_{-2} B^{-2}$ | $-1$ | 6 |
| 4 | $K_0 K_{-2} K_{-1} B^{-4}$ | $-1$ | 8 |

Indeed $VW=K_1 K_{-1} K_{-2} K_{-4} B^{-4}$ and $WV=K_0 K_{-2} K_{-1} K_{-3} B^{-4}$. Change one factor at a time from the former to the latter, using $K_{i+1} K_i^{-1}=\operatorname{Ad}_{B^i}R$. This gives the stated product for $(VW)(WV)^{-1}$.

Set $g=\widehat t$. This true relation has zero exponent vector. The signed areas intrinsic to the factors $V_0^{\epsilon_j}$ cancel. All $b(L(u_j))$ vanish, and the determinant cross terms between factors vanish because their exponent vectors are parallel. Hence
$$
c(g)=4(0+2-6-8)=-48.
$$

### 7.3. Preparing the second lift

Let $N$ be the normal closure in $F$ of all $[V,\operatorname{Ad}_h W]$ with $h$ fixing the root. All elements of $N$ are true relations, and they have zero exponent vector and zero signed area since the two commutator entries have the same exponent vector.

Consider the auxiliary quotient $Q=F/(N\langle\!\langle R\rangle\!\rangle)$, where the double brackets mean normal closure. No assertion that $R$ is a true relation is used. In this quotient $K$ is central, since $B,D$ generate $F$ and $R=[B,K]$. Also $V=W=K^2 B^{-2}$. In particular all conjugates of $B^2$ commute in $Q$. Indeed the defining relations of $N$ imply that $B^2$ commutes with $\operatorname{Ad}_h B^2$ for $h$ fixing the root. For arbitrary $h$ we may replace $h$ by $hB$ to fix the root if necessary, and this does not change $\operatorname{Ad}_h B^2$. Conjugating proves the claim for any two conjugates.

To index these conjugates, use the auxiliary left action of $F$ on the integers with $B(n)=-n$ and $D(n)=1-n$. This left action composes rightmost map first. Its kernel is the normal closure of $B^2$ and $K$. Indeed modulo these squares any reduced word in $B,D$ alternates, giving a nonzero translation at positive even length and a reflection at odd length. The stabilizer of zero is generated by this kernel and $B$. Its elements therefore centralize $B^2$ in $Q$. This proves that $\operatorname{Ad}_u B^2$ in $Q$ depends only on the integer $u(0)$. Denote it by $Z_{u(0)}$. Conjugation by $f$ sends $Z_n$ to $Z_{f(n)}$.

In the auxiliary action $A=B^{-1}D$ translates by $-1$. Thus $L(A)$ translates by $-1$, $L(B)$ by $1$, and $L(D)$ by zero. In particular $L(J^{-1})$ translates by $1$, and the four conjugators $L(u_j)L(J^{-1})$ send zero to $1,-1,-1,-3$. Since $V=K^2 B^{-2}$ in $Q$, collecting the four commuting contributions gives
$$
g=Z_{-3} Z_1^{-1}\quad\text{in }Q.
$$
The word $H=A^2B$ acts on the integer line by $n\mapsto-2-n$, exchanging $-3,1$. It follows that $g\,\operatorname{Ad}_H g$ is trivial in $Q$. This word is a true relation with zero exponent vector and area $-96$.

By the definition of $Q$ there exists $n\in N$ such that $t'=n^{-1}g\,\operatorname{Ad}_H g$ belongs to the normal closure of $R$. The correction preserves the true relation, its zero exponent vector and its area. Write $t'$ as a finite product of conjugates of $R^{\pm1}$. Its area forces the signed sum of the powers to be $24$. Section 7.2 now gives a true relation $\widehat{t'}$ with exponent vector $(96,48)$. On passage to positive tokens its length is congruent to $144\equiv4\pmod5$. Together with $CBABA$ this gives gcd one. Section 2 proves the pulse exists.

This argument proves existence without minimizing the pulse. It covers the final two representatives and completes the critical irreducible classification.

**Scope of the calculation.** Run the script with standard Python and assertions enabled. Its final block uses the quotient argument above. It divides the doubled area by $c(R)$, checks exact divisibility, multiplies the quotient by $e(V_0)$ and checks coprimality modulo five. It constructs neither the correcting word $n$ nor the second lift.
