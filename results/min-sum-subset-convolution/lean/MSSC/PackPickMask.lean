import MSSC.PackMaskRead
import MSSC.PackCombinations

/-! A fixed quota on an arbitrary mask of allowed positions.
All indices use the binary order of the allowed positions. -/
namespace MSSC.Edition2.Masks
open Combinations Covering.Quota MSSC.Edition2.Suffix

def pick (n s a i : Nat) := scatter n s (unrank (ones n s) a i)
def number (n s a x : Nat) := rank (ones n s) a (gather n s x)
def Fits (n s a x : Nat) := x < 2^n ∧ Sub n x s ∧ ones n x = a

variable {n s a i x : Nat}

theorem pick_fits (h : i < ways (ones n s) a) : Fits n s a (pick n s a i) :=
  ⟨scatter_lt ..,scatter_sub _ _ _,(scatter_count ..).trans (unrank_ones h)⟩

theorem number_pick (h : i < ways (ones n s) a) : number n s a (pick n s a i) = i := by
  rw [number,pick,gather_scatter _ _ _ (unrank_lt h),rank_unrank h]

theorem Fits.index (h : Fits n s a x) : number n s a x < ways (ones n s) a :=
  rank_lt (gather_lt ..) ((h.2.1.gather_count h.1).trans h.2.2)

theorem Fits.restore (h : Fits n s a x) : pick n s a (number n s a x) = x := by
  rw [pick,number,unrank_rank (gather_lt ..) ((h.2.1.gather_count h.1).trans h.2.2),
    h.2.1.deposit h.1]

theorem Fits.split (h : Fits n s a x) (hs : s < 2^n) :
    Union n x (s ^^^ x) s ∧ Fits n s (ones n s-a) (s ^^^ x) := by
  have u := h.2.1.difference
  have c := union_count u
  rw [h.2.2] at c
  exact ⟨u,Nat.xor_lt_two_pow hs h.1,fun j hj => by have := u j hj; omega,by omega⟩

theorem fits_of_union {y : Nat} (h : Union n x y s) (hx : x < 2^n) (ha : ones n x = a) :
    Fits n s a x :=
  ⟨hx,fun j hj => by have := h j hj;omega,ha⟩

variable {I : Type} {S : Scope I} {d b c v : I → Nat}

theorem read_pick (D : Reads S d) (B : Reads S b) (C : Reads S c) (V : Reads S v)
    (cap : Poly S.n d) (h : ∀ y, v y < ways (ones (d y) (b y)) (c y)) :
    Reads S (fun y => pick (d y) (b y) (c y) (v y)) :=
  D.scatter B (read_unrank (B.ones D cap) C V (cap.le fun _ => ones_le ..) h) cap

theorem read_number (D : Reads S d) (B : Reads S b) (C : Reads S c) (V : Reads S v)
    (cap : Poly S.n d) :
    Reads S (fun y => number (d y) (b y) (c y) (v y)) :=
  read_rank (B.ones D cap) C (D.gather B V cap) (cap.le fun _ => ones_le ..)

end MSSC.Edition2.Masks
