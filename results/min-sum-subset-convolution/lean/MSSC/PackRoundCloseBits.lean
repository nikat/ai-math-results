import MSSC.PackRoundCloseHistory
import MSSC.PackQueryTotals
import MSSC.PackFiniteRead

/-! Recover the least of the bit sums 0, 1, 2 from one integer.
The value 3 means that no cut contributed. A strict radix bound
prevents the total weight of smaller powers reaching the next one. -/
namespace MSSC.Edition2.Rounds
open MSSC.Pack Dense

def decode (R : Nat) (z : Int) :=
  if z.toNat = 0 then 3 else if z.toNat < R then 2 else if z.toNat < R * R then 1 else 0

theorem read_decode {I : Type} {S : Scope I} {R : I → Nat} {z : I → Int}
    (r : Reads S R) (a : Read S z) :
    Reads S (fun i => decode (R i) (z i)) :=
  a.toNat.ite_eq (.const _ 0) (.const _ 3)
    (a.toNat.ite_lt r (.const _ 2) (a.toNat.ite_lt (r.mul r) (.const _ 1) (.const _ 0)))

theorem decode_le (R : Nat) (z : Int) : decode R z ≤ 3 := by
  unfold decode
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem decode_empty {R : Nat} {z : Int} (nn : 0 ≤ z) : decode R z = 3 ↔ z = 0 := by
  unfold decode
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem threshold {R b : Nat} {z : Int} (r : 0 < R) (k : b ≤ 2) :
    decode R z ≤ b ↔ (R : Int)^(2-b) ≤ z := by
  have le : R ≤ R*R := Nat.le_mul_of_pos_right _ r
  rw [← Int.natCast_pow]
  unfold decode
  rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl|rfl|rfl <;>
    simp only [Nat.sub_zero,show 2-1 = (1:Nat) by rfl,Nat.sub_self,Nat.pow_zero,Nat.pow_one,
      show R^2 = R*R by rw [Nat.pow_succ,Nat.pow_one]] <;>
    split <;> first | omega | (split <;> first | omega | (split <;> omega))

private theorem term_le {α : Type} {xs : List α} {f : α → Int} (a : ∀ x, 0 ≤ f x)
    (i : α) (mem : i ∈ xs) : f i ≤ accum xs f := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [accum_cons]
    rcases List.mem_cons.mp mem with rfl|m
    · have := sum_nonneg (xs:=xs) a
      omega
    · have := a x
      have := ih m
      omega

variable {C K M R : Nat} {κ : Fin C → Nat} {bit : Fin C → Fin K → Nat}
    {f : Fin C → Fin K → Int} {hit : Fin C → Fin K → Prop}

theorem one_term_le (nn : ∀ c u, 0 ≤ f c u) (c : Fin C) (u : Fin K) :
    f c u ≤ total C (fun i => total K (f i)) :=
  Int.le_trans (term_le (nn c) u (List.mem_finRange _))
    (term_le (f:=fun i => total K (f i)) (fun i => sum_nonneg (nn i)) c (List.mem_finRange _))

theorem all_terms_le {B : Int} (h : ∀ c u, f c u ≤ B) :
    total C (fun i => total K (f i)) ≤ (↑(C*K) : Int) * B := by
  have inner (i : Fin C) : total K (f i) ≤ (K:Int)*B := by
    have a := accum_le (xs:=List.finRange K) (f:=f i) (v:=fun _ => B) (fun u _ => h i u)
    rwa [sum_const,List.length_finRange] at a
  have v := accum_le (xs:=List.finRange C) (f:=fun i => total K (f i))
    (v:=fun _ => (K:Int)*B) (fun i _ => inner i)
  rwa [sum_const,List.length_finRange,← Int.mul_assoc,← Int.natCast_mul] at v

/-- The contribution may be signed in the ambient RAM. Only the
displayed equalities for contributing and absent cuts are needed. -/
theorem decode_le_iff {b : Nat} (k : b ≤ 2) (room : M*K*C < R)
    (pos : ∀ c, 0 < κ c) (cap : ∀ c, κ c ≤ M)
    (bits : ∀ c u, bit c u ≤ 2)
    (yes : ∀ c u, hit c u → f c u = (κ c : Int)*(R:Int)^(2-bit c u))
    (no : ∀ c u, ¬hit c u → f c u = 0) :
    decode R (total C (fun c => total K (f c))) ≤ b ↔
      ∃ c u, hit c u ∧ bit c u ≤ b := by
  have r : 0 < R := Nat.lt_of_le_of_lt (Nat.zero_le _) room
  have nn (c : Fin C) (u : Fin K) : 0 ≤ f c u := by
    by_cases p : hit c u
    · rw [yes c u p]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (Int.natCast_nonneg _))
    · rw [no c u p]
      exact Int.le_refl _
  rw [threshold r k]
  constructor
  · intro large
    apply Classical.byContradiction
    intro none
    have gt (c : Fin C) (u : Fin K) (p : hit c u) : b < bit c u :=
      Nat.lt_of_not_le fun le => none ⟨c,u,p,le⟩
    by_cases top : b = 2
    · have zero (c : Fin C) (u : Fin K) : f c u ≤ 0 := by
        rw [no c u (fun p => by have := gt c u p; have := bits c u; omega)]
        exact Int.le_refl _
      have upper := all_terms_le zero
      rw [Int.mul_zero] at upper
      have := Int.pow_pos (m:=2-b) (Int.natCast_pos.mpr r)
      omega
    let e := 1-b
    have power : 2-b = e+1 := by unfold e; omega
    have bound (c : Fin C) (u : Fin K) : f c u ≤ (M:Int)*(R:Int)^e := by
      by_cases p : hit c u
      · have le : 2-bit c u ≤ e := by have := gt c u p; omega
        rw [yes c u p,← Int.natCast_pow,← Int.natCast_pow,← Int.natCast_mul,← Int.natCast_mul]
        exact Int.ofNat_le.mpr (Nat.mul_le_mul (cap c) (Nat.pow_le_pow_right r le))
      · rw [no c u p]
        exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (Int.natCast_nonneg _))
    have upper := all_terms_le bound
    have lt : C*K*M < R := by
      rw [Nat.mul_comm C K,Nat.mul_comm _ M,← Nat.mul_assoc]
      exact room
    rw [← Int.mul_assoc,← Int.natCast_mul] at upper
    rw [power,Int.pow_succ'] at large
    exact (Int.not_lt.mpr large) (Int.lt_of_le_of_lt upper
      (Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr lt) (Int.pow_pos (Int.natCast_pos.mpr r))))
  · rintro ⟨c,u,p,le⟩
    apply Int.le_trans _ (one_term_le nn c u)
    rw [yes c u p,← Int.natCast_pow,← Int.natCast_pow,← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.le_trans
      (Nat.pow_le_pow_right r (by omega)) (Nat.le_mul_of_pos_left _ (pos c)))

end MSSC.Edition2.Rounds
