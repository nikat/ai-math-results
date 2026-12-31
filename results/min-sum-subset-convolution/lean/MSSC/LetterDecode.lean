import MSSC.LetterFrame

/-! Decode all the local tests of the mixed tensor using the
enumerated input and output alphabets. -/
namespace MSSC.RAM.Flow.LetterK.Frame
open Covering Covering.Bundle DonorK Kron MosaicK GridK

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}
    (C : Frame L p i m d w) (l : Join.Label n) (fit : C.Match l)

include fit

theorem alphabet : Alphabet p i C.input L.T C.slot (C.output l) := by
  constructor
  · intro a _ E hE j k
    change (L.T.A (pairFin (pairFin _ (address L.t (C.extract a.1 j)))
      (L.first C.slot E j))).first k = _
    rw [L.first_eq _ _ _ (fit.first E hE j)]
  · intro y hy j k
    change (L.T.B (L.second C.slot y j)).second k = _
    rw [L.second_eq _ _ _ (fit.second y hy j)]
  · intro a _ E hE j k hk
    change (L.T.A (pairFin (pairFin _ (address L.t (C.extract a.1 j)))
      (L.first C.slot E j))).mask (L.T.C (C.output l j)).split k = _
    rw [L.first_eq _ _ _ (fit.first E hE j),C.output_eq l fit j]
    exact fit.action _ _ _ hk

variable (A B : Nat)

theorem output_ok
    (right : ∀ j, C.F j = true → bitsOf C.J j = bitsOf l.2 j)
    (mem : C.key l ∈ C.pool)
    (full : ∀ j a, p.field (C.slot j a) = false → bitsOf l.1 (C.slot j a) = true)
    (size : suffixWeight (pack C.loc l.1) = A+B) :
    Output p i C.input L.T C.slot l (C.shift l) (C.output l) C.J C.pool
      (OrbitK.tag L.R m C.pool) A B := by
  refine ⟨right,mem,?_,?_,?_,?_,full,size⟩
  · intro j
    rw [C.output_eq l fit j]
    exact L.digit_val _ _ C.size _ mem j
  · intro j a
    rw [C.output_eq l fit j]
    exact fit.split j a
  · intro j a ha
    rw [C.output_eq l fit j]
    exact (L.jb_bits _ _ _ _ _).trans (by rw [fit.split j a,ha,Bool.true_and])
  · intro j a ha
    rw [C.output_eq l fit j]
    exact (L.pb_bits _ _ _ _ _ _ _).trans (by rw [fit.split j a,ha,Bool.true_and])

end MSSC.RAM.Flow.LetterK.Frame
