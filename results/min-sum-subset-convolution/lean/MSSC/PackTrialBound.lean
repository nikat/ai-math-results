import MSSC.PackIncrementLoop

/-! The signed occurrence formula gives a uniform width for every
entry that may be accumulated, including a partial batch. -/
namespace MSSC.Edition2.Dense
open Block Parcel Contraction Sparse Combinations Covering.Quota

variable {I : Type} {S : Scope I} {n : I → Nat} {X : I → Feed}

theorem source_width (h : Parcel.Source S n X) (masks : Reads S (fun i => 2^n i)) :
    ∃ b, Poly S.n b ∧ ∀ i j, j < 2^n i → (X i j).2.natAbs ≤ 2^b i := by
  let k := fun i => 2^n i
  have v := h (View.pick S k) masks.index (fun i => i.2.isLt)
  obtain ⟨d,p⟩ := v.2.short
  exact ⟨fun i => (S.n i+2)^d,⟨d,fun _ => Nat.le_refl _⟩,
    fun i j hj => size_of_data (p ⟨i,j,hj⟩)⟩

theorem product_bound {x y : Int} {a b : Nat} (hx : x.natAbs ≤ 2^a) (hy : y.natAbs ≤ 2^b) :
    (x*y).natAbs ≤ 2^(a+b) := by rw [Int.natAbs_mul,Nat.pow_add]; exact Nat.mul_le_mul hx hy

theorem total_bound {n m b : Nat} {f : Fin n → Int}
    (len : n ≤ m) (cap : ∀ i, (f i).natAbs ≤ 2^b) :
    (total n f).natAbs ≤ 2^(m.log2+1+b) := by
  rw [Nat.pow_add]
  apply sum_magnitude
  · rw [List.length_finRange]
    exact Nat.le_trans len (Nat.le_of_lt Nat.lt_log2_self)
  · exact fun _ _ => cap _

variable {m d r : Nat} {p : Sheet m d r} {v : I → Pattern p}
    {w : I → Parcel p} {t : I → Trial}

theorem Pattern.Input.cutCount (h : Pattern.Input S v) :
    Reads S (fun i => (v i).cutCount) :=
  (read_ways (h.x.add h.y) h.x (h.D.le fun _ => Nat.le_add_right ..)).mul
    ((Reads.const _ p.cuts).power h.b h.B)

namespace Trial.Input

theorem weight_cap (h : Trial.Input S (fun i => (v i).n) (fun i => (v i).cellCount) t) :
    ∃ b, Poly S.n b ∧ ∀ i c a u, ((t i).weight (v i) c a u).natAbs ≤ 2^b i := by
  have masks := (Reads.const _ 2).power h.size h.cap
  obtain ⟨x,X,hx⟩ := source_width (X:=fun i => (t i).X) h.X masks
  obtain ⟨y,Y,hy⟩ := source_width (X:=fun i => (t i).Y) h.Y masks
  obtain ⟨z,Z,hz⟩ := source_width (X:=fun i => (t i).Z) h.Z masks
  obtain ⟨d,D⟩ := h.gate.short
  have cap : Poly S.n (fun i => (S.n i+2)^d) := ⟨d,fun _ => Nat.le_refl _⟩
  refine ⟨_,(Z.add cap).add (X.add Y),?_⟩
  intro i c a u
  exact product_bound (product_bound (hz i _ ((v i).T_lt c)) (size_of_data (D ⟨i,c⟩)))
    (product_bound (hx i _ ((v i).donor_lt c a u)) (hy i _ ((v i).B_lt c u)))

theorem thin (h : Trial.Input S (fun i => (w i).v.n) (fun i => (w i).v.cellCount) t)
    (data : Parcel.Input S w) (o : Output) (l : Leg) :
    Thin S.n (fun i => (t i).batch o l (w i)) := by
  obtain ⟨b,B,cap⟩ := h.weight_cap (v:=fun i => (w i).v)
  have upper := (data.candidates.mul data.locals).mul data.unions
  have time := data.task.cutCount.log_poly
  have a := data.addresses.log_poly
  have one := Poly.const S.n 1
  refine ⟨_,(upper.log_poly.add one).add ((a.add one).add ((time.add one).add B)),?_⟩
  intro i j
  have le : (w i).kept.length ≤ (w i).candidates := by
    rw [kept]
    exact Nat.le_trans (List.length_filter_le ..) (by rw [List.length_range];exact Nat.le_refl _)
  refine total_bound (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)) ?_
  intro k
  apply total_bound (Nat.le_refl _)
  intro a
  apply total_bound (Nat.le_refl _)
  intro u
  unfold Trial.term
  split
  · exact cap _ _ _ _
  · exact Nat.zero_le _

end Trial.Input
end MSSC.Edition2.Dense
