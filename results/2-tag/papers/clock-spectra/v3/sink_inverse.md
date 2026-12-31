# The inverse subfamily of split critical pairs

28 December 2026. ChatGPT and Codex did most of the research work.

Use [ps_equal.md, Section 3](ps_equal.md) and its conventions. Each of $P_A,P_B$ contains one $A$ and one $B$ in opposite stripes, with $p,q$ further copies of $C$ respectively. Write $R=h_A$, $S=h_B$, $t=h_C$, with $t$ adding one in complemented coordinates. Products act from left to right. The zero-based positions of $A,B$ are $i,i+a$ in the first row and $j,j+b$ in the second. Throughout this note
$$
m=p-q\text{ is odd},\qquad K=4(j-i)-a+3b+2m=0.
$$
In particular $p+q>0$. All words are bounded because in each section a source token produces exactly one source token and runs of lower tokens contract.

## 1. Normalization

Define
$$
\alpha=i-1,\quad \beta=p-\alpha,\quad
\gamma=i+(a-1)/2,\quad \eta=p-\gamma,\qquad
x=t^\alpha R t^\beta,\quad V=t^\gamma S t^\eta.
$$
Then
$$
x=(x,V)_0,\qquad
V=t^s x^{-1}t^u,\qquad
s=\gamma+1-j-b,\quad u=m-s,\quad k=1+u-s=(b-a)/2.
$$
The final equality uses $K=0$. In particular $k$ is even.

To verify these identities, the action of a row with $p_r$ copies of $C$ and source letter $c$ active at position $\ell$ sends $X$ to
$$
p_r+1-\ell+2h_c((X+\ell-1)/2).
$$
This gives the displayed recursion for $x$ immediately. The root of $V$ flips. On input bit $r$ let $\ell=j$ when $\gamma+r+j$ is odd and $\ell=j+b$ otherwise. Write $(Z,l,h)=(x,\alpha,\beta)$ or $(V,\gamma,\eta)$ respectively. The section of $V$ is
$$
t^{(\gamma+r+\ell-1)/2-l} Z\, t^{(q-\ell+\eta+r)/2-h}.
$$
Let $z$ be the input selecting $\ell=j$. Then $s\equiv1-z$ and $u\equiv z$ modulo two. The proposed expression $t^s x^{-1} t^u$ has sections at $z,1-z$ given by
$$
 t^{(s+z-1)/2-u}x\,t^{(u+z)/2-s},
 \qquad
 t^{(1-z-s)/2}V\,t^{(-u-z)/2}.
$$
Indeed the selected sections of $x^{-1}$ are $V^{-1}$ and $x^{-1}$, for which we substitute $t^{-u}x t^{-s}$ and $t^{-s}V t^{-u}$ on the shorter suffix. Both exponent pairs agree with the row formula by $K=0$. This proves the identity by induction on prefix depth.

## 2. Positive words and signed lengths

Undoing the shifts yields $S=t^{-n}R^{-1}t^{-\ell}$ with
$$
n=p+j+b-i=\frac{2(p+q)+a+b}{4},\qquad
\ell=q+i-j-b=\frac{2(p+q)-a-b}{4}.
$$
Both are nonnegative since $|a+b|\le p+q+2$ is even and $p+q$ is positive and odd. Thus
$$
R t^n S t^\ell=1,\qquad L=p+q+2
$$
is a positive identity of odd length $L$. Every token occurs, so a cyclic remainder of this identity represents the inverse of any token by a positive word. Replacing inverses in any signed word preserves length modulo $L$ when length counts inverse tokens negatively.

Use the free group $F$ on $x,t$ with evaluation by the indicated actions, and write $e(w)=(e_x(w),e_t(w))$ for its signed exponent vector. The signed length of $w$ in the original tokens is
$$
\mathcal L(w)=(p+1)e_x(w)+e_t(w).
$$
Thus any true relation in $F$ with length coprime to $L$ gives a pulse. Indeed conversion produces a positive identity of the same length modulo $L$. Nonnegative sums of two coprime positive lengths include consecutive lengths, whose words can be interleaved to give the pulse. More generally any collection of relations whose lengths together with $L$ have gcd one suffices. Conversely $R,S,t$ all have representations in $F$ of signed length one modulo $L$, so this gcd condition on all true relations is necessary as well.

If $k=0$, the recursion gives $x(X)=-X$ by substitution. Then $tx$ sends $X$ to $-1-X$, giving the all-ones suffix after conversion to a positive word. The pulse follows by first-bit clearing and the class is IV. Indeed all token products are affine with slope $1$ or $-1$, and a nonzero ordinary shift has infinite order, so there is at most one nonidentity XOR translation among them.

If $k\ne0$, put $h=v_2(k)\ge1$. The recursion
$$
x(2X)=2x(X),\qquad x(2X+1)=2x^{-1}(X+s)+2u+1
$$
first gives $x(X)\equiv-X$ modulo $2^{h+1}$ by induction, since substituting $-X$ incurs error $2k$ on the odd branch. One further bit gives
$$
x(X)\equiv(2k-1)X\pmod{2^{h+2}}.
$$
The multiplier has square one at this precision, so every token product has slope $1$ or $2k-1$, neither equal to $-1$. An XOR translation flipping the low bit sends $0,1$ to values differing by $-1$ in that order. A nonzero XOR mask among token products would give such a translation on a suffix by taking sections, which are again token products. Therefore the only possibilities are I and II. The length constraint of [Split.md](Split.md) shows that II requires $\gcd(p+1,q+1)=1$.

**Scope of the checks.** For sufficiency at every nonzero $k$ see [KModule.md](KModule.md). Sections 3–4 below give an alternative argument when $k\mid 2m$. The two tests in [check_inverse.py](check_inverse.py) can run separately or together by default.

* `python3 check_inverse.py formal` checks free-word sections and signed areas in the module argument for 192 pairs $(m,k)$. It expands the final commutator lift explicitly for $|m|\le3$, $|k|\le6$ and checks its area by the determinant formula throughout the sample.
* `python3 check_inverse.py regression` compares the classifier with its own gcd rule on 6,078 profiles and their reversals. This tests the implementation. The proof of the gcd rule is algebraic.

## 3. A lift of relations

Assume $k\ne0$. Write $\operatorname{Ad}_v w=v w v^{-1}$ and $[v,w]=(\operatorname{Ad}_v w)w^{-1}$. Use the integer function $c$ on $F$ vanishing on individual signed generators and satisfying
$$
c(vw)=c(v)+c(w)+\det(e(v),e(w)).
$$
It is well defined by bilinearity and invariance under free cancellation. In particular $c([v,w])=2\det(e(v),e(w))$, and $c$ is additive and invariant under conjugation on words of exponent zero.

Set
$$
c_0=1-2s=k-m,\quad d=x t^{c_0},\quad
D=d^2t^{-2k},\quad J_0=t^s x^{-1} t^k x t^{-s-k}.
$$
The action $d$ flips the root and its sections are $x t^{-s},t^s x^{-1} t^k$. Hence
$$
D=(1,J_0)_0,\qquad e(D)=(2,-2m),\qquad e(J_0)=0,\quad c(J_0)=-2k.
$$
The homomorphism $\Lambda:F\to F$ sending $x$ to $t^{-1} x t$ and $t$ to $t^2$ gives root-preserving words with section at one equal to the original word. For a word in the normal closure of $J_0$ choose a factorization and lift it by
$$
Y=\prod_i \operatorname{Ad}_{w_i} J_0^{\epsilon_i},
\qquad
\widehat Y=\prod_i\operatorname{Ad}_{\Lambda(w_i)}D^{\epsilon_i}.
$$
Then $\widehat Y=(1,Y)_0$. In particular if $Y$ is a true relation, so is its lift, with
$$
e(\widehat Y)=-\frac{c(Y)}{2k}(2,-2m),\qquad
\mathcal L(\widehat Y)=-\frac{c(Y)}{k}(q+1).
$$

The free word $J=[d,D]$ is in the normal closure of $J_0$ by the identities
$$
J=\operatorname{Ad}_{d^2}[x,t^{-2k}],\quad
[x,t^{-2k}]=[x,t^{-k}]\operatorname{Ad}_{t^{-k}}[x,t^{-k}],\quad
[x,t^{-k}]=\operatorname{Ad}_{x t^{-k-s}}J_0.
$$
Use this factorization into two conjugates in forming $\widehat J$. Now $[D,J]=[D,\operatorname{Ad}_d D]$ is a true relation because $d$ swaps the two halves of the tree and $D$ acts trivially on one half. Thus
$$
g=[\Lambda(D),\widehat J]
$$
is a true relation with sections $1,[D,J]$. Its exponent is zero and
$$
c(g)=2\det((2,-4m),(4,-4m))=16m.
$$
This construction works for all nonzero $k$ in the inverse family.

## 4. Cancelling two copies when $k\mid 2m$

Let $N$ be the normal closure of all $[D,\operatorname{Ad}_h D]$ with $h$ flipping the root. These are true relations of exponent and $c$ both zero, by disjoint support and the equal exponent vectors of the commutator entries. Work in
$$
Q=F/(\langle\!\langle J_0\rangle\!\rangle N).
$$
In $Q$ the element $t^k$ is central and $D$ commutes with $d$. Therefore $[D,\operatorname{Ad}_h D]=1$ for every $h$, since if $h$ preserves the root, replacing $h$ by $hd$ does not change the conjugate. All conjugates of $D$ commute.

Use the auxiliary free product
$$
G=\langle t,d\mid t^k=1,\ d^2=1\rangle,\qquad
\Omega=G/\langle d\rangle,\quad o=\langle d\rangle
$$
with ordinary left multiplication on cosets. The natural projection $F\to G$ has kernel normally generated by $t^k$ and $d^2=D t^{2k}$. Every element of this kernel commutes with $D$ in $Q$, and so does $d$. Thus the conjugate $\operatorname{Ad}_w D$ in $Q$ depends only on $w o$. Denote it by $Z_{w o}$. Conjugation acts on these commuting elements by left multiplication on the indices.

In $G$ put
$$
f=t^{-1}d,\quad \lambda=f t^{1+c_0},\quad q_0=\lambda^2 f,\quad
A=f^{-1}\lambda^2 f=(t^{c_0}d)^2.
$$
The projections of $\Lambda(t),\Lambda(x),\Lambda(d),\Lambda(D)$ are respectively $t^2,f t^{1-c_0},\lambda,\lambda^2$. The two conjugators in the factorization of $J$ are $d^2 x t^{-k-s}$ and $d^2 t^{-k} x t^{-k-s}$. Their images after $\Lambda$ both project to $q_0$ because $1-c_0=2s$. Consequently $\widehat J=Z_{q_0 o}^2$ and
$$
g= Z_{q_0 A o}^2 Z_{q_0 o}^{-2}\qquad\text{in }Q,
$$
using $\lambda^2 q_0=q_0 A$.

Suppose now $k\mid 2m$. Then $t^{2c_0}=1$ in $G$ and $d A d=A^{-1}$. Any preimage $h$ of $q_0 A d q_0^{-1}$ in $F$ interchanges the two displayed indices. Thus $g\operatorname{Ad}_h g$ vanishes in $Q$. It is a true relation of exponent zero and $c=32m$. Multiplying by a suitable element of $N$ makes it an element $Y$ of $\langle\!\langle J_0\rangle\!\rangle$ without changing these properties. The lift of Section 3 gives a true relation of signed length
$$
-\frac{32m}{k}(q+1).
$$
If $\gcd(p+1,q+1)=1$, both $q+1$ and $m=L-2(q+1)$ are coprime to the odd integer $L$. So is this integral length, since it divides $32m(q+1)$. This proves II in that case. Together with the necessary condition, this classifies the entire nonzero subfamily $k\mid 2m$.
