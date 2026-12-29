# A module of relators for the inverse case

This note resolves the nonaffine inverse case of [Split.md](Split.md). Products act in order of application. ChatGPT and Codex did most of the research work.

## 1. Two formal generators and the lift

Use the recursion
$$
U=(U,t^a U^{-1}t^b)_0,\qquad t=(1,t)_1,
\quad m=a+b\text{ odd},\quad k=1-a+b\ne0.
$$
Thus $k$ is even. In the free group $F$ on $h=U t^{-m}$ and $t$, put
$$
R=t^k h t^{-k} h^{-1},\quad D=h t^k h t^{-k},\quad E=h^2,
\qquad \operatorname{Ad}_v f=v f v^{-1},\quad [v,f]=(\operatorname{Ad}_v f)f^{-1}.
$$
A true relator is a word acting trivially on every binary stream. Recall that $R$ need not be a true relator. Both $h$ and $t$ flip the root. Write $L$ for the substitution $U\mapsto U$, $t\mapsto t^2$. Thus $L(h)=J=h t^{-m}$. Each $L(v)$ fixes the root and its section at input zero is $v$. Direct substitution gives
$$
D=(1,\operatorname{Ad}_{t^a U^{-1}}R)_0,\qquad
B=\operatorname{Ad}_{h t^k}D=(R,1)_0,
$$
since $h t^k=L(U t^{-a})t$. A chosen decomposition
$$
r=\prod_i\operatorname{Ad}_{v_i}R^{\epsilon_i},
\qquad \epsilon_i\in\{1,-1\}
$$
gives a lift $\widehat r=\prod_i\operatorname{Ad}_{L(v_i)}B^{\epsilon_i}$ with sections $(r,1)$ and zero flip. If $r$ is a true relator, so is this lift. No uniqueness of the lift is needed.

Write $\alpha(f),\beta(f)$ for signed exponents on $h,t$. Write $c(f)$ for the signed area defined in [irr_proof.md, Section 7](irr_proof.md), using the ordered basis $h,t$. Thus $c([v,f])=2(\alpha(v)\beta(f)-\beta(v)\alpha(f))$ and $c(R)=-2k$. For every chosen decomposition
$$
\alpha(\widehat r)=2\sum_i\epsilon_i,\quad \beta(\widehat r)=0,\quad
c(\widehat r)=\sum_i\epsilon_i(c(B)-4\beta(L(v_i))).
$$
These follow by additivity on factors with parallel exponent vectors.

## 2. The module

Let $N$ be the normal subgroup of all true relators with zero exponents and zero signed area. Work in $Q=F/(N\langle\!\langle R\rangle\!\rangle)$. In this quotient $t^k$ is central and $D=B=E$. For $g$ flipping the root, $[\operatorname{Ad}_gD,D]$ lies in $N$ since its entries have disjoint support and equal exponent vectors. The images of $\operatorname{Ad}_gE$ and $E$ therefore commute. For $g$ fixing the root use $gh$ to obtain the same conclusion. All conjugates of $E$ commute in $Q$.

Let $M$ be the resulting abelian normal subgroup, written additively, and denote the image of $E$ by $e$. Conjugation on $M$ factors through $\Gamma=Q/M$, where $h^2=1$ and $t^k$ acts trivially. A product of conjugates of $R$ as above has lift with image $\sum_i\epsilon_i L(v_i)e$. In computing this image we can disregard factors in $\langle\!\langle R\rangle\!\rangle$ inside any conjugator $v_i$ because $L(R)=[t^{2k},J]=1$ in $Q$.

## 3. A central element

The true relator $w=[D,\operatorname{Ad}_{h t^k}D]$ admits the following decomposition. Put
$$
d=\operatorname{Ad}_h R,\quad
d'=d(\operatorname{Ad}_{E t^k}R)(\operatorname{Ad}_E R).
$$
Then $D=dE$ and $\operatorname{Ad}_{h t^k}D=d'E$. Hence
$$
w=d(\operatorname{Ad}_E d')(\operatorname{Ad}_E d^{-1})(d')^{-1}.
$$
The lift has zero exponents and area $16m$. Indeed the signed sum of $\beta(L(v_i))$ is $2\beta(L(E))=-4m$. Its image in $M$ is $2(J^2-1)J^2e$. Conjugate by $J^{-2}$ to obtain a true relator $f$ with the same area and exponents and image
$$
z=2(J^2-1)e.
$$
Every commutator of $f$ with any word belongs to $N$, so $z$ is central in $Q$. If some integer $n>0$ gives $nz=0$, then $f^n$ can be corrected by an element of $N$ to lie in the normal closure of $R$. The corrected relator has area $16mn$ and hence its lift has signed exponents $(-16mn/k,0)$.

## 4. Nilpotence on the module

Set $X=h t^m$. Let $S$ be the image of $L(F)=\langle J,t^2\rangle$ in $\Gamma$. This contains every word with even root flip. Indeed $m$ is odd, so $h t=J t^{m+1}$ and $t h=t^{1-m}J^{-1}$ lie in $S$, using $h^2=1$ there. Together with $t^2$ these generate all even products of $h,t$ and their inverses. In particular every generator of $M$ is $v e$ for some $v\in S$, as right multiplication by $h$ preserves $e$ and changes the flip. The group $S$ is normal of index at most two.

For arbitrary $v\in F$, set $r=\operatorname{Ad}_v R$, $P=(\operatorname{Ad}_r D)D^{-1}$. Since $r$ fixes the root, $P$ is supported on the same half as $D$. For any $g$ flipping the root, $y=[\operatorname{Ad}_g D,P]$ is a true relator with a chosen decomposition into conjugates of $R$. Indeed
$$
P=r\operatorname{Ad}_D(r^{-1}),\qquad y=(\operatorname{Ad}_{\operatorname{Ad}_g D} P)P^{-1}.
$$
The resulting lift has zero exponents and area zero. The two factors of $P$ have opposite signs, so the common change of conjugator in $\operatorname{Ad}_{\operatorname{Ad}_g D}P$ has no effect on their signed sum of $\beta(L(v_i))$. Therefore the lift belongs to $N$. Using $L(D)=J^2$ in $Q$ gives
$$
(\operatorname{Ad}_{L(g)} J^2-1)(1-J^2)L(v)e=0.
$$
When $g$ fixes the root one may use $gh$ since $L(h)=J$ centralizes $J^2$. Conjugation by $S$ now yields
$$
(A-1)(B'-1)M=0
$$
for any two $S$-conjugates $A,B'$ of $J^2$. The same holds for $S$-conjugates of $X^2$ since $hJ^2h=X^{-2}$ in $\Gamma$.

Let $I_J,I_X$ be the two-sided ideals of $\mathbb Z[S]$ generated by $J^2-1,X^2-1$ respectively. The preceding identities give $I_J^2M=I_X^2M=0$ by moving group elements in a product to the right through conjugation. Every product of three of these ideals repeats one of them and lies in its square, since the ideals are two-sided. In particular
$$
(I_J+I_X)^3 M=0.
$$

## 5. A second family of lifts

Use the following notation from here onward, with operators on $M$ understood whenever they act on vectors.
$$
l=t^m,\qquad \tau=l^2,\qquad r=J=h l^{-1},\qquad s=X=h l,\qquad
n=|k|/\gcd(k,2m).
$$
Thus $\tau^n$ acts trivially. Define
$$
P_i=\operatorname{Ad}_{\tau^i}(r^2)-1,\qquad
Q_i=\operatorname{Ad}_{\tau^i}(s^2)-1,\qquad
E_i=\tau^i e,\qquad F_i=\tau^i r e .
$$
Indices on these objects may be taken modulo $n$. By Section 4 all products of two $P$ operators, or of two $Q$ operators, vanish. Write $I=I_J+I_X$. Modulo $I$ the letters $r,s$ act as involutions, with $s=r\tau$ and $r\tau r=\tau^{-1}$. In particular calculations modulo $I$ are legitimate immediately before applying a product of two operators from $I$, by $I^3 M=0$.

Put
$$
Y=[t^k,D]=R\operatorname{Ad}_{h t^k} R,\qquad
\widehat Y=B\operatorname{Ad}_{L(h t^k)}B.
$$
The word $Y$ is supported on the same half as $D$. For any $w$ flipping the root, the word
$$
f_w=[L(\operatorname{Ad}_w D),\widehat Y]
$$
has zero flip and sections $([\operatorname{Ad}_w D,Y],1)$. Thus it is a true relator. Its area is $16m$ from the exponent vectors $(2,-2m),(4,0)$. It has image $z$ in $Q$ by comparison with $f$ in Section 3. Since $\widehat Y$ has image $(1+r)e$ and $L(D)$ has image $r^2$, this gives
$$
(\operatorname{Ad}_{L(w)} r^2-1)(1+r)e=z .
$$
We can replace $w$ by $wh$ without changing the operator, so every $w$ is allowed in this identity. Conjugating by $S$ gives the first identity below, since the conjugator of $r^2$ can still be chosen independently. Conjugating also by $h$ gives the second, using $hrh=s^{-1}$ in $\Gamma$, and multiplication by $s$ to turn $1+s^{-1}$ into $1+s$. Indeed all $S$-conjugates of $s^2$ occur, and for such a conjugate $A$, $A^{-1}-1=-(A-1)$ as operators.

For all $v\in S$ and arbitrary $S$-conjugates $P$ of $r^2-1$ and $Q_*$ of $s^2-1$, we have
$$
P v(1+r)e=z,\qquad Q_* v(1+s)e=-z .
$$
Here $hz=z$ and all other group elements also fix $z$.

## 6. Mixed products

In Sections 6 through 8 work over $\mathbb Z[1/2]$, replacing $M$ by its localization. A vanishing identity for an integral vector in this module means that some power of two kills that vector in the original module. Let $M_0$ be the span of the translates of $e$ under $h,l$. We show that $P_iQ_j$ and $Q_jP_i$ vanish on $M_0$.

For $P,Q_*$ as in Section 5 both products $P Q_*$ and $Q_* P$ kill all $v(1+r)e$ and $v(1+s)e$ for $v\in S$. Indeed $Q_* P v(1+r)e=Q_* z=0$. In the other order, put $A=1+Q_*$. Then
$$
P Q_* v(1+r)e=A(A^{-1}PA)v(1+r)e-Pv(1+r)e=Az-z=0.
$$
The identities with $1+s$ follow by interchanging the roles.

Fix either ordered product $T$ of $P_i,Q_j$. Consequently $T(E_b+F_b)=T(E_b+F_{b-1})=0$, using $\tau^b s e\equiv F_{b-1}$ modulo $IM$ and $I^3M=0$. Thus $T E_b$ is independent of $b$. But
$$
P_i E_i=z/2,\qquad Q_j E_j=-z/2.
$$
Indeed the first identity follows from Section 3, and the second by conjugating with $h$ and using $s^{-2}-1=-(s^2-1)$. Evaluating at $b=i$ or $b=j$ according to the rightmost factor shows $T E_b=0$, and then $T F_b=0$.

Every word in $h,l$ in $\Gamma$ can be rewritten as a word in $r,s$ followed by $1$ or $h$, since $l=hs$, $hrh=s^{-1}$ and $hsh=r^{-1}$. Modulo $I$ the $r,s$ word reduces to $\tau^b$ or $\tau^b r$. Since $h$ fixes $e$, the generators of $M_0$ reduce to $E_b,F_b$ modulo $IM$. This proves the asserted mixed vanishing.

Let $I_0$ denote the ideal generated by $r^2-1,s^2-1$ in the group ring of $\langle r,s\rangle$. We now have $I_0^2 M_0=0$. Indeed on a product of two conjugates of these operators the conjugators can be reduced modulo $I$ by $I^3M=0$. Each reduced conjugator has form $\tau^i$ or $\tau^i r$. Since $r\equiv\tau s$ modulo $I$, the latter conjugator yields $P_i$ on the first square and $Q_{i+1}$ on the second, after subtracting the identity. The ideal action is preserved by conjugation by $h$, which interchanges squares with inverse squares.

In particular we can use the dihedral rules $r^2=s^2=1$, $r\tau r=\tau^{-1}$ on $M_0/I_0 M_0$ and on $I_0 M_0$. We shall also use
$$
\sum_{i\bmod n}P_i=\sum_{i\bmod n}Q_i
\quad\text{on }M_0.
$$
Indeed $r\tau r^{-1}=s^2\tau^{-1}r^{-2}$ since $\tau=r^{-1}s$. Raise both sides to the power $n$. On expanding the right side, move every $\tau^{-1}$ to the right and drop all products of two terms from $I_0$. Since $\tau^n$ acts trivially the result is $1+\sum Q_i-\sum P_i$, proving the equality.

## 7. One more lift

Define $\delta$ on $F$ by
$$
\delta(h)=e,\qquad \delta(t)=0,\qquad
\delta(uv)=\delta(u)+L(u)\delta(v).
$$
For a true relator $w$ with zero exponents and $c(w)=16m$, we have
$$
\delta(w)=4z .
$$
To prove this, lift $[t^k,w]$ using $[t^k,uv]=[t^k,u]\operatorname{Ad}_u[t^k,v]$. A positive $h$ in $w$ contributes a conjugate of $R$ by its preceding prefix. A negative $h$ contributes a conjugate of $R^{-1}$ by its prefix including that negative letter. The image of this lift is exactly $\delta(w)$. The signed sum of the $h$ exponents of these conjugators vanishes, since each step from $b$ to $b+1$ in the $h$ count is matched by one from $b+1$ to $b$. The signed sum of their $t$ exponents equals $-c(w)/2$, by summing the area formula along the closed path of exponents. Thus $\beta(L(v))=2\beta(v)-m \alpha(v)$ and Section 1 give zero exponents and area $4c(w)$ for the lift. Comparing with $f^4$ proves the identity.

Apply this to $f_w$ from Section 5, choosing
$$
w=t^{mi} h^\epsilon,\qquad i\in\mathbb Z,\qquad \epsilon\in\{0,1\}
$$
with $w$ flipping the root. Put $u=2i$ for the rest of the calculation, and $b_*=r\tau^{-1}=r s^{-1}r$. All computations now stay on $M_0$, since the only powers of $t$ outside the subgroup generated by $l$ occur in multiples of $k$ and act trivially. We have $L^2(w)=\tau^u b_*^\epsilon$ and $b_*\equiv\tau r$ modulo $I_0$. Also
$$
b_*^2=(\operatorname{Ad}_{r s^{-1}}r^2)(\operatorname{Ad}_r s^{-2})r^2
=1+P_0+P_1-Q_1
$$
as operators on $M_0$. In this calculation $r s^{-1}$ reduces to $\tau$, and $r$ reduces to $\tau s$, in conjugation on the first-order terms.

Write $f_w=[A,C]$ with $A=L(\operatorname{Ad}_w D)$ and $C=\widehat Y$. Since $L^2(D)=b_*^2$ and $L(B)=r^2$ in $Q$, we have
$$
L(A)=1+P_u+P_{u+1}-Q_{u+1},\qquad
L(C)=1+P_0+P_1
$$
on $M_0$. These operators commute. Write $\omega=(1+r)e$ and $\eta=(1+\tau r)e$. Modulo $I_0 M_0$ we have
$$
\delta(A)\equiv \tau^u\eta,\qquad \delta(C)\equiv(1+\tau r)\omega .
$$
Indeed $\delta(L(D))=(1+b_*)e$ since $L(D)=r t^{2k} r t^{-2k}$ as a free word. The conjugator contributes $\tau^u b_*^\epsilon$, with $b_*^\epsilon$ fixing $(1+b_*)e$ modulo $I_0 M_0$. Likewise $\delta(B)\equiv r(1+r)e\equiv\omega$, and the second copy of $B$ in $C$ contributes $b_*\omega$. In both arguments the derivative of a conjugator itself cancels modulo $I_0 M_0$ because the conjugated element acts trivially there after applying $L$.

The product rule gives
$$
4z=\delta(f_w)=(1-L(C))\delta(A)+(L(A)-1)\delta(C).
$$
The displayed congruences suffice because $I_0^2 M_0=0$. Since $r\omega\equiv\omega$ modulo $I_0 M_0$, the term $(P_u+P_{u+1})(1+\tau r)\omega$ is $4z$ by Section 5. Cancelling gives, for every even integer $u$,
$$
Q_{u+1}(1+\tau)\omega+(P_0+P_1)\tau^u\eta=0. \tag{1}
$$

## 8. Summing the identities

We prove $nz=0$ in the localized module. If $n$ is odd, even $u$ run through all residues modulo $n$. Sum (1) over them. By Section 6 the sum of the $Q_i$ equals the sum of the $P_i$, so the first term gives $2nz$ by Section 5. Since $\sum \tau^u \eta=\sum \tau^u \omega$ over a complete period, the second term gives $2nz$ as well. Thus $4nz=0$ as desired.

For even $n$ all sums below over even indices use the $n/2$ even residues modulo $n$. To retain the information in the missing odd indices, put
$$
C_i=2P_0 E_i-z,\qquad x_i=C_i-C_{i+1},\qquad y_i=C_{i-1}-C_i.
$$
The vectors $C_i$ belong to $I_0 M_0$. On that submodule $r^2=s^2=1$. Thus
$$
r C_i=-C_{-i},\qquad h C_i=-l^{-1} C_{-i}.
$$
Indeed $r$ commutes with $P_0$, $r E_i\equiv F_{-i}$ modulo $I_0 M_0$, and $P_0(E_{-i}+F_{-i})=z$. Also $hr=l^{-1}$. Conjugating the defining formula for $C_i$ gives
$$
2P_j E_i=z+\tau^j C_{i-j},\qquad
2Q_j E_i=-z+\tau^j l^{-1}C_{i-j}.
$$
The second identity uses $hP_0h=-Q_0$ and $h E_i\equiv E_{-i}$ modulo $I_0 M_0$ since $h\tau h=s r^{-1}\equiv\tau^{-1}$ there and $Q_0$ kills $I_0 M_0$.

Evaluate twice (1) using
$$
P_j(E_i+F_i)=z,\qquad Q_j(E_i+F_{i-1})=-z.
$$
The first term of twice (1) is
$$
2Q_{u+1}(E_0+F_0+E_1+F_1)
=-4z+2Q_{u+1}(E_0-E_2)
=-4z+l^{2u+1}(x_{-u}+y_{-u}).
$$
The second term is
$$
2(P_0+P_1)(E_u+F_{u+1})
=4z+2(P_0+P_1)(E_u-E_{u+1})
=4z+x_u+\tau y_u .
$$
Consequently
$$
x_u+\tau y_u+l^{2u+1}(x_{-u}+y_{-u})=0 .
$$
Subtract $l^{2u+1}$ times the same equation at $-u$. Since $l^2=\tau$ this yields
$$
(1-\tau)(x_u+l^{2u+1} y_{-u})=0 . \tag{2}
$$

Now sum twice (1) over even $u$. Let $Q_{\rm ev}$ and $Q_{\rm od}$ be the sums of $Q_j$ over even and odd indices. Since $Q_{\rm od}\tau=\tau Q_{\rm ev}$ and $(Q_{\rm od}+Q_{\rm ev})\omega=nz$, the sum of the first terms is
$$
2nz+2(\tau-1)Q_{\rm ev}\omega
=2nz+(\tau-1)\sum_{u\ \mathrm{even}}l^{-2u-1} x_u.
$$
For the last equality use $2Q_j\omega=-2z+2Q_j(E_0-E_1)=-2z+l^{2j-1}x_{-j}$ and reindex. The sum of the second terms is
$$
2nz+(1-\tau)\sum_{u\ \mathrm{even}} x_u,
$$
because $\sum y_u=-\sum x_u$ over the even residues. Therefore
$$
4nz=(\tau-1)\sum_{u\ \mathrm{even}}(1-l^{-2u-1})x_u
=(\tau-1)\sum_{u\ \mathrm{even}}(x_u+y_{-u})=0 .
$$
The second equality follows by multiplying (2) by $l^{-2u-1}$. The last sum vanishes by periodicity. This finishes the even case.

## 9. Returning to integral lengths

We have proved that $2^j n z=0$ in the original module for some $j\ge0$. By Section 3 there is a true relator with exponents on $h,t$ equal to
$$
\left(-\frac{16m 2^j n}{k},0\right)
=\left(\pm\frac{16m 2^j}{\gcd(k,2m)},0\right).
$$
This is a nonzero integer exponent on $h$ dividing $16m 2^j$. Every odd prime divisor of this exponent divides $m$.

In the notation of [sink_inverse.md, Sections 1 and 2](sink_inverse.md), take $U=x$, $a=s$, $b=u$, so $m=p-q$ and $h=x t^{-m}$. Its signed token length is $q+1$. If $\gcd(p+1,q+1)=1$, the odd identity length $p+q+2$ is coprime to both $q+1$ and $m$. Hence the signed length just constructed is coprime to that odd length. Conversion to positive words and interleaving as in that note give the pulse. Together with the necessity from [Split.md](Split.md), this proves **class II exactly when $\gcd(p+1,q+1)=1$**, and **class I otherwise**, in the nonaffine inverse case.
