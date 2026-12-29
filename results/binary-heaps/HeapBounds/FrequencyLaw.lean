import HeapBounds.FrequencyLayer

/-! The size-31 lottery with its full ordered states. Every combinator
is indexed by the original real distribution. -/
namespace HeapBounds.Truncation.Concrete.Count
open Exact Boundary
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def tokens : Exact token :=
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

def fill (x : fifteen.Directed) : Exact (fill31 x) := level31.vacant true x

def sideT (o : fifteen.S) : Exact (onT o) :=
  split 30 (by decide)
    ((level15.J false held).bind fun x => fill (.e false x o))
    ((level15.K false held).bind fun x => fill (.d x o))

def sideU (w : fifteen.Known) (o : fifteen.S) (b : Bool) : Exact (onU w o b) :=
  split 30 (by decide)
    ((level15.J b w).bind fun x => fill (.e true x o))
    (split 15 (by decide)
      ((level15.J b w).bind fun x => fill (.d o (.inl x)))
      ((level15.K b w).bind fun x => fill (.d o x)))

def orient (j k : ℕ) : Exact (orientation j k) := by
  unfold orientation
  dsimp only
  split_ifs
  · exact sideU _ _ _
  · exact sideU _ _ _

def outputs (c : ℕ) : Exact (heldOutput c) := by
  unfold heldOutput
  dsimp only
  split_ifs
  · exact mix 14 29 (by decide) (by decide) (sideT _) (sideU _ _ _)
  · exact mix 14 29 (by decide) (by decide) (sideT _) (fair (orient _ _) (orient _ _))
  · exact mix 14 29 (by decide) (by decide) (sideT _) (orient _ _)

def pair (i j : ℕ) : Exact (normalPair i j) :=
  fair (fill (.d (code i) (code j))) (fill (.d (code j) (code i)))

def outputLaw : ∀ t, Exact (output t)
  | .held c => outputs c
  | .mixed => pair 13 18
  | .same => pair 13 13

def all31 : Exact law31 := tokens.bind outputLaw

end
end HeapBounds.Truncation.Concrete.Count
#print axioms HeapBounds.Truncation.Concrete.Count.all31
