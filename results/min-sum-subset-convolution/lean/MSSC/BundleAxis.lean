import MSSC.BundlePart

/-! Reuse prepared data across splits while allowing the score worker
to use the words below the first minimum. For n at least three
all addresses from 64 through 79 are available to the tensor loop. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Tier

variable {n β k q Q₀ Q d : Nat} {ρ : Roles} {f g h : Table n} {m v : Mem}

def axisKept (n i : Nat) : Prop :=
  i < 2 ∨ i = 8 ∨ i = 9 ∨ i = 32 ∨ 40 ≤ i ∧ i ≤ 42 ∨ 64+3*2^n ≤ i ∧ i < 135*2^n

theorem prepared_transfer (pos : 1 ≤ n) (rd : AxisK.Prepared β k q f g h ρ m)
    (same : ∀ i, axisKept n i → v i = m i) :
    AxisK.Prepared β k q f g h ρ v := by
  have two : 2 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  unfold axisKept at same
  have eq : AxisK.minima n v = AxisK.minima n m := by
    funext i
    exact same (recordAddr n i.val) (by unfold recordAddr; have := i.isLt; omega)
  have curr : Refine.Current β k f g v := by
    refine ⟨rd.scaled.arrays.frame ?_, (same 8 (by omega)).trans rd.scaled.left,
      (same 9 (by omega)).trans rd.scaled.level, ?_⟩
    · intro i hi
      unfold Copy.Protected Pack.base at hi
      exact same i (by omega)
    · change Convolution _ _ (AxisK.minima n v)
      rw [eq]
      exact rd.scaled.minima
  have start : Scale.start n = 130*2^n := by unfold Scale.start Pack.base; omega
  refine ⟨⟨curr,?_,?_⟩,eq.trans rd.height,
    ⟨(same _ (by omega)).trans rd.head.x,(same _ (by omega)).trans rd.head.y,
      (same _ (by omega)).trans rd.head.z,(same _ (by omega)).trans rd.head.bits⟩,
    ⟨fun i => (same _ (by omega)).trans (rd.vals.left i),
      fun i => (same _ (by omega)).trans (rd.vals.right i),
      fun i => (same _ (by omega)).trans (rd.vals.target i)⟩⟩
  · intro i
    exact (same _ (by have := i.isLt; omega)).trans (rd.scaled.lword i)
  · intro i
    exact (same _ (by have := i.isLt; omega)).trans (rd.scaled.rword i)

theorem shared_transfer (s : Plan n) (pos : 1 ≤ n)
    (rd : ShiftK.Shared s β k q Q₀ f g h m d) (ptr : v 49 = d) (modulus : v 46 = Q)
    (same : ∀ i, axisKept n i ∨ i = d+1 ∨ d+3 ≤ i ∧ i < ShapeK.base s d → v i = m i) :
    ShiftK.Shared s β k q Q f g h v d := by
  have base := ShapeK.base_eq (s:=s) (d:=d)
  refine ⟨ptr,(same _ (.inr (.inl rfl))).trans rd.num,rd.first.change ?_,rd.second.change ?_,
    prepared_transfer pos rd.prepared (fun i hi => same i (.inl hi)),modulus⟩
  · intro i hi top
    rw [ShapeK.span_tp] at top
    unfold ShapeK.srcA at hi top
    exact same i (.inr (.inr (by omega)))
  · intro i hi top
    rw [ShapeK.span_jp] at top
    unfold ShapeK.srcC ShapeK.srcA at hi top
    exact same i (.inr (.inr (by omega)))

end MSSC.RAM.Flow.BundleK
