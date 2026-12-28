# From ordinary 2-tag steps to selectable rings

Use the table in `SerialTag32.tsv`. E denotes the letter named by an underscore. All bit operations below take place over the field with two elements.

## Passes

Reading a word of length m for exactly $\lceil m/2\rceil$ steps concatenates the productions of its letters in positions 0, 2, 4, and so on. If m is odd the first appended letter is also consumed. In every working pass the header provides that letter.

A starting L-phase word has header R X, followed by pairs lPx E or lAx E for each physical bit x of the clock or a block. One pass gives phase W. A W header is R X for h = 0 and T E for h = 1. Clock cells are $E^x$ followed by wP0 wP1. Block cells are ax bx. In this paragraph x in a letter name denotes a bit suffix. Even block lengths preserve alignment. W yields a pair sPj xPj for each clock cell, where j is the running prefix XOR including the current cell. The block pairs yield sAx xAx on even alignment or sAx xBx on odd alignment. Let b be the final clock parity.

- With b = 0 and h = 0 the next pass selects the s letters, regenerating the initial L format. The clock has advanced by one prefix transform F.
- With b = 1 the first header letter is consumed. The remaining X produces E D E, losing its first E. The D pass starts with D E and uses the productions of the d letters. If its length parity is q, the following pass reads the side q of each resulting pair. The header R L from D becomes R X for q = 0 or T E for q = 1. The old value of h is immaterial.
- With b = 0 and h = 1 the result starts L X. At report length 2n the next n steps yield a word of length 2n + 1 with E in every even position. The next n steps leave E. X can occur only as the second letter of R X or L X. In the active case the L of a potential L X is consumed by the preceding odd pass. The T generated in the erasure pass is skipped. Thus there is no earlier or repeated report. The header and the clock exclude premature halting.

## Block operation

For b = 1, a block is selected if W reaches it in even alignment. Let p be the XOR of previously selected old block bits, and q that of all selected old block bits. A selected physical word V becomes $F(V)\oplus(1\oplus p\oplus q)\mathbf{1}$. Each xA1 contributes one extra leading E, and the dA1 dA0 order accounts for the complement. An unselected word with p = 0 is toggled by q. For p = 1, q = 1 every bit is duplicated. For p = 1, q = 0 the word becomes as many ones as its old Hamming weight. Indeed xBx contributes dAx dGx and the two sides of dGx give exactly the duplication or filter. The filter is used only at positive weight. Clock pairs contribute zero to the D parity. Empty selection leaves every block unchanged and sets h to zero.

## Logical representation

For length H a power of two define $(TV)_j=\bigoplus_{i\supseteq j}V_i$, with containment on binary digits. The transform is self-inverse by counting intermediate subsets. Equivalently T replaces z by $1+z$ in a polynomial whose coefficients are V. T sends a word of all ones to the last unit vector. F is multiplication by $(1+z)^{-1}$ modulo $z^H$. Substituting $1+z$ gives multiplication by $z^{-1}$ modulo $1+z^H$, a cyclic left shift. The parity of a physical ring is the head of TV. Consequently a selected ring appends its old head XOR $1\oplus p\oplus q$. A passive ring with p = 0 toggles only its logical last bit by q.

For the initial physical clock T(Y), the active indicator at time t equals $Y_t$. An address d counts clock cells after a block. Its W prefix parity is coordinate $K-1-d$ of the advanced physical clock. The supersets of that binary index are $K-1-j$ for submasks j of d. Therefore on an active tick selection is the XOR of $Y_{t-j}$ over nonzero submasks j of d, with cyclic time.

For a selection at t, `pack.py` places ones at t and at $t-d$ for each desired address. Nonzero submasks of all addresses are forbidden as distances between pulses of distinct packets. Addresses are incomparable under bit inclusion, and no difference between two addresses is a forbidden distance. These finite conditions are checked in `labels`. The preparation pulses thus make empty selections. The adjacent reset pulse after each command is also empty since every address is even. The unguarded test reserves a zero instead. The trailing gap prevents wraparound interference. The accelerator recovers the pulses from the actual starting queue.

## Short accumulator

A hexadecimal digit u selects the four final blocks with mask u XOR 8. The first digit of a control instruction also selects the indicated rings. For a C head x and no earlier selection, KEEP[j] restores x, DROP[j] writes zero, and each leaves the short register in state S of the truth table bit indexed by $2s+x$ in j. Here $S(s)=(1,1^{1+s},1,1)$. For an incoming prefix replace x by that prefix XOR x. This follows by applying the block formula for each digit and accumulating the XOR of q values. The two consecutive words 3eb and 65d write two copies of s to blank positions and restore S(0). At a test without C, digit 2 selects the second and last blocks and gives q = s. If s = 0, digit a restores S(0). The finite checker in `verify.py` evaluates the accumulator instructions directly from these formulas. The clock used in this experiment is packed as described in the README.
