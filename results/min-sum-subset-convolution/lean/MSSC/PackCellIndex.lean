import MSSC.PackLittleRead

/-! A prefix cell is indexed first by its second mask and then by
the compressed first mask on all remaining positions. Its quotas
can be zero, including at width zero. -/
namespace MSSC.Edition2.Masks
open Combinations Covering.Quota MSSC.Edition2.Suffix Kron

structure Cell (m i j : Nat) where
  I : Nat
  J : Nat
  wI : I < 2^m
  wJ : J < 2^m
  aI : ones m I = i
  aJ : ones m J = j
  empty : Apart m I J

namespace Cell
variable {m i j : Nat} (x : Cell m i j)

def count (m i j : Nat) := ways m j * ways (m-j) i
def free := Suffix.flip m x.J
def O := x.free ^^^ x.I
def code := gather m x.free x.I

theorem free_lt : x.free < 2^m := flip_lt x.wJ
theorem width : ones m x.free = m-j := by
  have h := flip_ones x.J m
  rw [x.aJ] at h
  unfold free;omega

theorem contained : Sub m x.I x.free := apart_flip.mp x.empty

theorem fits : Fits m x.free i x.I := ⟨x.wI,x.contained,x.aI⟩

theorem split : Union m x.I x.O x.free ∧ Fits m x.free (m-j-i) x.O := by
  have h := x.fits.split x.free_lt
  rwa [x.width] at h

theorem code_lt : x.code < 2^(m-j) := by rw [← x.width];exact gather_lt ..

theorem code_count : ones (m-j) x.code = i := by
  rw [← x.width];exact (x.contained.gather_count x.wI).trans x.aI

theorem restore : scatter m x.free x.code = x.I := x.contained.deposit x.wI

theorem recover : Join.remainder m x.O x.J = x.I := by
  rw [Join.remainder,O,free,Suffix.flip,Suffix.flip]
  have s (a b c : Nat) : (a ^^^ b ^^^ c ^^^ a) ^^^ b = c := by
    rw [Nat.xor_assoc a b c,Nat.xor_comm a (b ^^^ c),Nat.xor_assoc (b ^^^ c),
      Nat.xor_self,Nat.xor_zero,Nat.xor_comm b c,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  exact s ..

def index : Fin (count m i j) :=
  pairFin ⟨rank m j x.J,rank_lt x.wJ x.aJ⟩
    ⟨rank (m-j) i x.code,rank_lt x.code_lt x.code_count⟩

def make (v : Fin (ways m j)) (w : Fin (ways (m-j) i)) : Cell m i j :=
  let y := unrank m j v.val
  let z := Suffix.flip m y
  let q := unrank (m-j) i w.val
  have a : ones m z = m-j := by
    have h := flip_ones y m
    have t : ones m y = j := unrank_ones v.isLt
    unfold z;omega
  ⟨scatter m z q,y,scatter_lt ..,unrank_lt v.isLt,
    (scatter_count ..).trans (by rw [a];exact unrank_ones w.isLt),unrank_ones v.isLt,
    apart_flip.mpr (scatter_sub _ _ _)⟩

def get (v : Fin (count m i j)) : Cell m i j := make (leftFin v) (rightFin v)

theorem ext {x y : Cell m i j} (a : x.I = y.I) (b : x.J = y.J) : x = y := by
  cases x;cases y;cases a;cases b;rfl

theorem get_index : get x.index = x := by
  apply ext
  · simp only [get,index,leftFin_pairFin,rightFin_pairFin,make,unrank_rank x.wJ x.aJ,
      unrank_rank x.code_lt x.code_count]
    exact x.restore
  · simp only [get,index,leftFin_pairFin,make,unrank_rank x.wJ x.aJ]

theorem code_make (v : Fin (ways m j)) (w : Fin (ways (m-j) i)) :
    (make v w).code = unrank (m-j) i w.val := by
  have h : unrank (m-j) i w.val < 2^ones m (make v w).free := by
    rw [width];exact unrank_lt w.isLt
  exact gather_scatter _ _ _ h

theorem index_make (v : Fin (ways m j)) (w : Fin (ways (m-j) i)) :
    (make v w).index = pairFin v w := by
  apply pairFin_inj.mpr
  constructor
  · exact Fin.ext (rank_unrank v.isLt)
  · apply Fin.ext
    dsimp only
    rw [code_make,rank_unrank w.isLt]

theorem index_get (v : Fin (count m i j)) : (get v).index = v :=
  (index_make ..).trans (pairFin_eta v)

end Cell
end MSSC.Edition2.Masks
