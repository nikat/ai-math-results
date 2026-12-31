# Four labels forced by the primitive section law

This note gives the common argument for the flat and nonzero-shear branches of ClockSpectra. It works with a single bounded word. The incidence graph can be reducible, and erasing productions are allowed.

## The local statement

A letter $i$ has production $P_i$ and token $h_i=g_{P_i}$. Here $g_w$ is the stream action of the physical word $w$. On input $x$, a sweep substitutes the letters in positions $x,x+2,\ldots$ counted from zero. The output is $x+|w|$ modulo two. A word is bounded if all its descendants have uniformly bounded length. In order of application the two-bit action and product formula are
$$
g(x,y)=(x+a(g),y+c(g)+xb(g)),\qquad
c(gh)=c(g)+c(h)+a(g)b(h).
$$
Both $a$ and $b$ add. The section $g_x$ is the action after reading $x$.

Suppose every token $g=h_i$ satisfies, for one common bit $\sigma$,
$$
(a,b,c)(g_x)=(y,0,y+a(g)+\sigma b(g)),\qquad y=c(g)+xb(g).
$$
This is the primitive law in [Primitive](Primitive.lean). Call a letter marked if its token has $b=1$. A bounded word containing any letter with $(a,b,c)\ne(0,0,0)$ forces all four labels below among the bounded letters.

| Token | Label | Weight |
|---|---|---:|
| Unmarked with $ac=00$ | $00$ | 0 |
| Unmarked with $ac\ne00$ | $ac$ | 2 |
| Marked | $01$ | 1 |

## Proof

Let $Q$ sum the weights $q_i$ of the indices in a word. Each stripe of $P_i$ indexes a token product with zero shear $b$, so contains an even number of marks. A stripe giving a nonzero pair therefore costs at least two. The two stripes of an unmarked row both give $R(a,c)=(c,a+c)$. For a mark one stripe has first flip one. Thus $Q(P_i)\ge 2q_i$.

Each occurrence in $w$ contributes its entire production to one child. Therefore the two child weights sum to at least $2Q(w)$. Among the descendants of the given bounded word, including itself, choose one of maximum weight. Both children attain the maximum. Inductively this holds at every later node. The letters occurring there form a closed set, and every row inequality on this set is an equality.

A marked row now spends its whole budget on its stripe of first flip one. The other stripe is trivial on the two bits, forcing $a=\sigma$. Its active stripe gives $11=R(01)$. Each nonzero stripe costs exactly two. After discarding zero-weight factors it contains either a single unmarked token of the required pair or two marks. Their first flips cancel, leaving only $01$ as a possible nonzero pair, the common label of both marks.

Thus the set of nonzero labels is closed under $01\to11\to10\to01$. It is nonempty by hypothesis. A parent of label $11$ needs one positive letter of label $10$ in each stripe. Its production has odd length, forcing at least one more letter, of label $00$.

## Consequences and Lean entry points

[Third](Third.lean) obtains the local law and the recurrence from common coefficients. Under full suffix projection a mask beginning with $a1$ gives a positive word, since its first stripe must flip. The primitive case is impossible on at most three letters, by the preceding proof. [Rigidity](Rigidity.lean) proves the maximum principle. [Primitive](Primitive.lean) proves `Primitive.four_labels` and applies it in both `Primitive.exclude` and `Flat.no_primitive`.

There is a further consequence on arbitrary alphabets. If no rule erases, replace each zero weight by one. All these rows have positive even length, so the inequalities persist. Pass to a second maximum below the first. The positive letters still present cannot produce any zero-weight letter, since both inequalities are equalities there. This gives a nonempty closed positive set at equality, contradicting the forced fourth label.

[PrimitiveSpectrum](PrimitiveSpectrum.lean) derives erasure, the entire spectrum and sharp costs under the local law. [PrimitiveForms](PrimitiveForms.lean) characterizes the four-letter case up to renaming. [ThreeCycle](ThreeCycle.lean) gives examples with both possible costs. [SectionBound](SectionBound.lean) proves a finite criterion for bounded tokens under the law, making the costs decidable. See [the proof in the draft](../../papers/clock-spectra/v3/ClockSpectra.md) for the hypotheses, formulas and converses.

ChatGPT and Codex did most of the research work.
