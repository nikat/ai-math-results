import HeapBounds.StakeLayer

/-! The size-31 lottery with its full ordered states. Every combinator
is indexed by the original real distribution. -/
namespace HeapBounds.Truncation.Concrete.Stake
open Game Boundary
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def tokens : Game token :=
  mix 4004 315000 (by decide) (by decide) (point (Token.held 0)) <|
  mix 3996 310996 (by decide) (by decide) (point (Token.held 1)) <|
  mix 16016 307000 (by decide) (by decide) (point (Token.held 2)) <|
  mix 43988 290984 (by decide) (by decide) (point (Token.held 3)) <|
  mix 7992 246996 (by decide) (by decide) (point (Token.held 4)) <|
  mix 4000 239004 (by decide) (by decide) (point (Token.held 6)) <|
  mix 28004 235004 (by decide) (by decide) (point (Token.held 8)) <|
  mix 16000 207000 (by decide) (by decide) (point (Token.held 9)) <|
  mix 17992 191000 (by decide) (by decide) (point (Token.held 18)) <|
  mix 56008 173008 (by decide) (by decide) (point (Token.held 19)) <|
  mix 16000 117000 (by decide) (by decide) (point (Token.held 24)) <|
  mix 2002 101000 (by decide) (by decide) (point (Token.held 25)) <|
  mix 9998 98998 (by decide) (by decide) (point (Token.held 28)) <|
  mix 1998 89000 (by decide) (by decide) (point (Token.held 30)) <|
  mix 2000 87002 (by decide) (by decide) (point (Token.held 31)) <|
  mix 6002 85002 (by decide) (by decide) (point (Token.held 33)) <|
  mix 4000 79000 (by decide) (by decide) (point (Token.held 34)) <|
  mix 70016 75000 (by decide) (by decide) (point Token.mixed) (point Token.same)

def fill (x : fifteen.Directed) : Game (fill31 x) := level31.vacant true x

def sideT (o : fifteen.S) : Game (onT o) :=
  split 30 (by decide)
    ((level15.J false held).bind fun x => fill (.e false x o))
    ((level15.K false held).bind fun x => fill (.d x o))

def sideU (w : fifteen.Known) (o : fifteen.S) (b : Bool) : Game (onU w o b) :=
  split 30 (by decide)
    ((level15.J b w).bind fun x => fill (.e true x o))
    (split 15 (by decide)
      ((level15.J b w).bind fun x => fill (.d o (.inl x)))
      ((level15.K b w).bind fun x => fill (.d o x)))

def choose {S : Type} (p : Prop) [Decidable p] {x y : Dist S}
    (a : Game x) (b : Game y) : Game (if p then x else y) where
  run op f n := if p then a.run op f n else b.run op f n
  ok := by
    intro A op f n r v price add leaf h
    by_cases hp : p
    · rw [ite_eq_left hp] at h ⊢
      exact a.ok v price add leaf h
    · rw [ite_eq_right hp] at h ⊢
      exact b.ok v price add leaf h

def orient (j k : ℕ) : Game (orientation j k) :=
  let v : seven.Directed := .d (sevenOf j) (sevenOf k)
  choose (j = 2) (sideU held (.inl v) true) (sideU v (.inl held) (j == 3))

def outputs (c : ℕ) : Game (heldOutput c) :=
  let i := c%25/5
  let j := c%5
  mix 14 29 (by decide) (by decide) (sideT (code c))
    (choose (c = 18) (sideU held (code c) true)
      (choose (c < 25) (fair (orient i j) (orient j i)) (orient i j)))

def pair (i j : ℕ) : Game (normalPair i j) :=
  fair (fill (.d (code i) (code j))) (fill (.d (code j) (code i)))

def outputLaw : ∀ t, Game (output t)
  | .held c => outputs c
  | .mixed => pair 13 18
  | .same => pair 13 13

def all31 : Game law31 := tokens.bind outputLaw

end
end HeapBounds.Truncation.Concrete.Stake
#print axioms HeapBounds.Truncation.Concrete.Stake.all31
