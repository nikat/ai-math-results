# Binary classification and a correction to Recognition, Section 4

The binary decision theorem is valid. Section 4 of the proof companion now uses a divisibility argument in the case $P_A=A$ with two copies of $B$ in one stripe of $P_B$. The claim that those copies necessarily cause unbounded growth is false. Intervening single copies of $A$ can change the local input received by a later production.

## A bounded counterexample

Take $P_A=A$ and $P_B=BAAABA$. Both copies of $B$ occupy even positions (0 and 4). Nevertheless $B$ has exactly 26 descendants including itself, and the maximum length is 20. The history $000001$ attains that length. [BinaryCorrection](BinaryCorrection.lean) gives all 26 input histories and a kernel-checked certificate of closure and distinctness. The spectrum is still class I.

## Replacement argument for both placements

Let $P_A=A$, let $P_B$ have exactly two copies of $B$, and put $q=|P_B|-1$. Suppose $q>1$. Call a word an identity if it is bounded and realizes the zero mask. We claim that every identity has length divisible by $q$.

Otherwise take a counterexample $w$ with the smallest possible number $k$ of copies of $B$. Among these choose one minimizing $|\,|w|-qk\,|$. Its length is even. If a stripe of $w$ contains $r$ copies of $B$, the corresponding successor is again an identity and has

$$
  |w'|=|w|/2+qr,\qquad k'=2r.
$$

The successor length cannot be divisible by $q$, since that would imply divisibility of $|w|$. Thus each successor has at least $k$ copies of $B$ by minimality. Their two counts sum to $2k$, so each equals $k$. Now

$$
  2\bigl(|w'|-qk\bigr)=|w|-qk.
$$

This strictly reduces the positive absolute difference, a contradiction.

A pulse word has odd length. Its two stripes differ in length by one. Both successors are identities, and their lengths differ from their respective stripe lengths by multiples of $q$. Both stripe lengths would therefore be divisible by $q$, impossible for $q>1$. Since every nonzero spectrum contains the pulse, the spectrum is class I. This proof needs no hypothesis on the placement of the two copies or on the boundedness of $B$.

[BinaryDivisibility](BinaryDivisibility.lean) formalizes the argument by induction on the two natural numbers. [Binary](Binary.lean) proves correctness of an executable classifier on all binary tables, including both erasing and nonerasing tables. [BinaryEven](BinaryEven.lean) includes the unary classifier.

ChatGPT and Codex did most of the research work.
