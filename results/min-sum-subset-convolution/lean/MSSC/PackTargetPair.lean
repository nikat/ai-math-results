import MSSC.PackDenseTarget

/-! Map each labelled occurrence into the two input streams.
An invalid occurrence is allowed to map to a zero term. Only the
restriction to valid occurrences is required to be injective. -/
namespace MSSC.Edition2.Dense.Target
open Block Masks Kron Combinations Covering.Quota MSSC.Edition2.Suffix

variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p} (z : Target w)

def inputX (b : Occ w) : w.Left :=
  pairFin (pairFin (pairFin z.row ⟨z.γ ^^^ b.1.val,Nat.xor_lt_two_pow z.γ_lt b.1.isLt⟩)
    (Little.code (z.partX b)))
      ⟨rank w.v.D w.v.X (z.U b.2.1),rank_lt (z.left _).1 (z.left _).2.2⟩
def inputY (b : Occ w) : w.Right :=
  pairFin (Little.code (z.partY b))
    ⟨rank w.v.D w.v.Y (z.V b.2.1),rank_lt (z.split _).2.1 (z.split _).2.2.2⟩

abbrev Raw (w : Parcel p) := w.Left × w.Right
def pair (b : Occ w) : Raw w := (z.inputX b,z.inputY b)

theorem unpackX (b : Occ w) :
    w.l (z.inputX b) = z.row ∧ w.a (z.inputX b) = z.γ ^^^ b.1.val ∧
      w.x (z.inputX b) = z.partX b ∧ w.U (z.inputX b) = z.U b.2.1 := by
  simp only [Parcel.l,Parcel.a,Parcel.x,Parcel.U,inputX,leftFin_pairFin,rightFin_pairFin,
    Little.digits_code,unrank_rank (z.left _).1 (z.left _).2.2,and_self]

theorem unpackY (b : Occ w) :
    w.y (z.inputY b) = z.partY b ∧ w.V (z.inputY b) = z.V b.2.1 := by
  simp only [Parcel.y,Parcel.V,inputY,leftFin_pairFin,rightFin_pairFin,
    Little.digits_code,unrank_rank (z.split _).2.1 (z.split _).2.2.2,and_self]

theorem direct (b : Occ w) :
    w.E (z.inputX b) = z.outerE b ∧ w.A (z.inputX b) = z.A b ∧ w.B (z.inputY b) = z.B b := by
  obtain ⟨r,a,j,u⟩ := z.unpackX b
  obtain ⟨k,v⟩ := z.unpackY b
  rw [Parcel.A,Parcel.B,Parcel.E,r,a,j,u,k,v,z.transport]
  exact ⟨rfl,rfl,rfl⟩

theorem injective (format : p.Format) (b c : Occ w)
    (valid : z.Valid b) (same : z.inputX b = z.inputX c) : b=c := by
  have a := (z.unpackX b).2.1.symm.trans ((congrArg w.a same).trans (z.unpackX c).2.1)
  have eq : b.1 = c.1 := by
    have e := congrArg (fun v => z.γ ^^^ v) a
    simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at e
    exact Fin.ext e
  have u : z.U b.2.1 = z.U c.2.1 :=
    (z.unpackX b).2.2.2.symm.trans ((congrArg w.U same).trans (z.unpackX c).2.2.2)
  have x := (z.unpackX b).2.2.1.symm.trans ((congrArg w.x same).trans (z.unpackX c).2.2.1)
  rw [partX,partX,← eq] at x
  have e := Sheet.source_inj format valid.2 x
  refine Prod.ext eq (Prod.ext (Fin.ext ?_) ?_)
  · rw [← z.nums,u,z.nums]
  · rw [← Little.code_digits b.2.2,e,Little.code_digits]

def product (x : w.Left) (y : w.Right) :=
  Tensor.product w.v.b fun i => p.L.T.tensor (w.atX x i) (w.atY y i) (z.test i)

theorem product_eq (x : w.Left) (y : w.Right) :
    z.product x y =
    p.term (w.row (w.l x)) (w.row z.row) (w.v.localCode z.γ)
      (w.v.localCode (z.γ ^^^ w.a x)) (w.x x) (w.y y) z.localCells := by
  rw [Sheet.term,Pattern.local_linear,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rfl

theorem product_binary (x : w.Left) (y : w.Right) : z.product x y = 0 ∨ z.product x y = 1 := by
  rw [z.product_eq];exact Sheet.term_binary ..

theorem product_one (format : p.Format) {b : Occ w} (valid : z.Valid b) :
    z.product (z.inputX b) (z.inputY b) = 1 := by
  obtain ⟨r,a,j,_⟩ := z.unpackX b
  rw [z.product_eq,r,a,j,(z.unpackY b).1,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,
    Sheet.term_one format]
  exact ⟨rfl,valid.2,Little.digits b.2.2,rfl,rfl⟩

end MSSC.Edition2.Dense.Target
