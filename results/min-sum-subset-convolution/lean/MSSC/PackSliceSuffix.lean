import MSSC.PackCellIndex

/-! The correction keys use the second suffix mask and a mask on its
complement. The bank uses the union and a mask inside that union.
Both representations describe the same disjoint pair. -/
namespace MSSC.Edition2.Masks.Join
open Combinations Kron Covering.Quota

section
variable {d a y : Nat}

theorem suffix_count (c : Cell d a y) : ones d (c.I ^^^ c.J) = a+y := by
  rw [← union_count c.empty.sum,c.aI,c.aJ]

theorem suffix_fits (c : Cell d a y) : Fits d (c.I ^^^ c.J) a c.I :=
  fits_of_union c.empty.sum c.wI c.aI

def suffixRank (c : Cell d a y) : Fin (ways d (a+y)) × Fin (ways (a+y) a) :=
  (⟨_,rank_lt (Nat.xor_lt_two_pow c.wI c.wJ) (suffix_count c)⟩,
    ⟨number d (c.I ^^^ c.J) a c.I,by
      have h := (suffix_fits c).index
      rwa [suffix_count] at h⟩)

theorem suffix_union (c : Cell d a y) :
    unrank d (a+y) (suffixRank c).1.val = c.I ^^^ c.J :=
  unrank_rank (Nat.xor_lt_two_pow c.wI c.wJ) (suffix_count c)

theorem suffix_pick (c : Cell d a y) :
    pick d (unrank d (a+y) (suffixRank c).1.val) a (suffixRank c).2.val = c.I := by
  rw [suffix_union]
  exact (suffix_fits c).restore

def suffixCell (s : Fin (ways d (a+y))) (k : Fin (ways (a+y) a)) : Cell d a y :=
  let t := unrank d (a+y) s.val
  let u := pick d t a k.val
  have width : ones d t = a+y := unrank_ones s.isLt
  have fit : Fits d t a u := pick_fits (by rw [width]; exact k.isLt)
  have split := fit.split (unrank_lt s.isLt)
  ⟨u,t ^^^ u,fit.1,split.2.1,fit.2.2,by
    rw [split.2.2.2,width,Nat.add_sub_cancel_left],fun i h => by
    rw [split.1 i h]
    have := binary t i
    omega⟩

theorem suffixCell_rank (c : Cell d a y) :
    suffixCell (d:=d) (a:=a) (y:=y) (suffixRank c).1 (suffixRank c).2 = c := by
  apply Cell.ext
  · exact suffix_pick c
  · change unrank d (a+y) (suffixRank c).1.val ^^^
      pick d (unrank d (a+y) (suffixRank c).1.val) a (suffixRank c).2.val = c.J
    rw [suffix_pick,suffix_union,Nat.xor_comm c.I,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem rank_suffixCell (s : Fin (ways d (a+y))) (k : Fin (ways (a+y) a)) :
    suffixRank (suffixCell (d:=d) (a:=a) (y:=y) s k) = (s,k) := by
  let c := suffixCell (d:=d) (a:=a) (y:=y) s k
  let t := unrank d (a+y) s.val
  have e : c.I ^^^ c.J = t := by
    change c.I ^^^ (t ^^^ c.I) = t
    rw [Nat.xor_comm t,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  apply Prod.ext
  · apply Fin.ext
    change rank d (a+y) (c.I ^^^ c.J) = s.val
    rw [e]
    exact rank_unrank s.isLt
  · apply Fin.ext
    change number d (c.I ^^^ c.J) a (pick d t a k.val) = k.val
    rw [e]
    exact number_pick (by rw [show ones d t = a+y from unrank_ones s.isLt]; exact k.isLt)

end

section
variable (d a y : Nat) (j : Fin (ways d y)) (x : Fin (ways (d-y) a))

def suffix : Fin (ways d (a+y)) × Fin (ways (a+y) a) := suffixRank (Cell.make j x)

theorem suffix_first :
    pick d (unrank d (a+y) (suffix d a y j x).1.val) a (suffix d a y j x).2.val =
      (Cell.make j x).I := suffix_pick _

theorem suffix_eq :
    unrank d (a+y) (suffix d a y j x).1.val ^^^
      pick d (unrank d (a+y) (suffix d a y j x).1.val) a (suffix d a y j x).2.val =
      unrank d y j.val :=
  congrArg Cell.J (suffixCell_rank (Cell.make j x))

theorem restore_suffix (s : Fin (ways d (a+y))) (k : Fin (ways (a+y) a)) :
    ∃ (j : Fin (ways d y)) (x : Fin (ways (d-y) a)), suffix d a y j x = (s,k) := by
  let c := suffixCell (d:=d) (a:=a) (y:=y) s k
  refine ⟨leftFin c.index,rightFin c.index,?_⟩
  change suffixRank (Cell.get c.index) = _
  rw [c.get_index]
  exact rank_suffixCell s k

end

theorem suffix_inj {d a y : Nat} {j j' : Fin (ways d y)} {x x' : Fin (ways (d-y) a)}
    (e : suffix d a y j x = suffix d a y j' x') : j = j' ∧ x = x' := by
  have h := congrArg (fun p => suffixCell (d:=d) (a:=a) (y:=y) p.1 p.2) e
  have c := ((suffixCell_rank (Cell.make j x)).symm.trans h).trans
    (suffixCell_rank (Cell.make j' x'))
  have idx := congrArg Cell.index c
  rw [Cell.index_make,Cell.index_make] at idx
  exact pairFin_inj.mp idx

theorem read_suffix {I : Type} {S : Scope I} {d a y : I → Nat}
    (hd : Reads S d) (ha : Reads S a) (hy : Reads S y) (pd : Poly S.n d)
    (j : ∀ i, Fin (ways (d i) (y i))) (x : ∀ i, Fin (ways (d i-y i) (a i)))
    (idx : Reads S (fun i => (j i).val)) (idy : Reads S (fun i => (x i).val)) :
    Reads S (fun i => (suffix (d i) (a i) (y i) (j i) (x i)).1.val) ∧
    Reads S (fun i => (suffix (d i) (a i) (y i) (j i) (x i)).2.val) := by
  let c := fun i => Cell.make (j i) (x i)
  have right : Reads S (fun i => (c i).J) := read_unrank hd hy idx pd (fun i => (j i).isLt)
  have free := right.flip hd pd (fun i => (c i).wJ)
  have code := read_unrank (hd.sub hy) ha idy (pd.le fun _ => Nat.sub_le ..) (fun i => (x i).isLt)
  have left : Reads S (fun i => (c i).I) := hd.scatter free code pd
  have mask := left.xor right hd pd (fun i => (c i).wI) (fun i => (c i).wJ)
  exact ⟨read_rank hd (ha.add hy) mask pd,read_number hd mask ha left pd⟩

end MSSC.Edition2.Masks.Join
