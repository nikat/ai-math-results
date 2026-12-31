import MSSC.SweepCore

/-! The word index and the padded input encoding preserve additive
rectangles. This permits independent row and column offsets. -/
namespace MSSC.RAM.Flow.GridK
open Kron

variable {p n k b : Nat}

private theorem index_last (x : Word p (n+1)) :
    (index x).val = p*(index (fun i : Fin n => x i.castSucc)).val + (x (Fin.last n)).val :=
  rfl

theorem index_rect (x y z w : Word p n)
    (h : ∀ j, (x j).val + (y j).val = (z j).val + (w j).val) :
    (index x).val + (index y).val = (index z).val + (index w).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
      (fun i => z i.castSucc) (fun i => w i.castSucc) (fun i => h i.castSucc)
    rw [index_last x,index_last y,index_last z,index_last w,Nat.add_add_add_comm,
      ←Nat.mul_add,step,Nat.mul_add,h (Fin.last n),Nat.add_add_add_comm]

theorem index_mono (x y : Word p n) (h : ∀ j, (x j).val ≤ (y j).val) :
    (index x).val ≤ (index y).val := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [index_last x,index_last y]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ _ (fun i => h i.castSucc))) (h _)

private theorem pack_at {d : Nat} (j : Fin d) (a : Fin k) :
    ∃ i : Fin (k*d), ∀ v : Word p (k*d), pack v j a = v i := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases j using Fin.lastCases with
    | last =>
      refine ⟨a.natAdd (k*d),fun v => ?_⟩
      rw [pack_last]
    | cast j =>
      obtain ⟨i,eq⟩ := ih j
      refine ⟨i.castAdd k,fun v => ?_⟩
      rw [pack_castSucc]
      exact eq (fun t => v (t.castAdd k))

open FuseK

variable (hk : 0 < k) (a₀ : Fin p)

theorem packWord_rect (x y z w : Word p n)
    (h : ∀ j, (x j).val + (y j).val = (z j).val + (w j).val) (j : Fin (n/k+1)) :
    (packWord hk a₀ x j).val + (packWord hk a₀ y j).val =
      (packWord hk a₀ z j).val + (packWord hk a₀ w j).val := by
  unfold packWord Kron.group
  apply index_rect
  intro a
  obtain ⟨i,eq⟩ := pack_at (p:=p) j a
  simp only [eq,pad]
  split
  · exact h _
  · rfl

theorem packWord_mono (x y : Word p n) (h : ∀ j, (x j).val ≤ (y j).val)
    (j : Fin (n/k+1)) : (packWord hk a₀ x j).val ≤ (packWord hk a₀ y j).val := by
  unfold packWord Kron.group
  apply index_mono
  intro a
  obtain ⟨i,eq⟩ := pack_at (p:=p) j a
  simp only [eq,pad]
  split
  · exact h _
  · exact Nat.le_refl _

theorem bundle_rect (x y z w : Raw p n b (n/k+1))
    (h : ∀ j, (x.1 j).val + (y.1 j).val = (z.1 j).val + (w.1 j).val)
    (hx : x.2.1 = z.2.1) (hy : y.2.1 = w.2.1) :
    (index (encode (bundle hk a₀ x)).1).val + (index (encode (bundle hk a₀ y)).1).val =
      (index (encode (bundle hk a₀ z)).1).val + (index (encode (bundle hk a₀ w)).1).val := by
  apply index_rect
  intro j
  simp only [encode,bundle,paired,pairFin_val,hx,hy]
  rw [Nat.add_add_add_comm,←Nat.add_mul,packWord_rect hk a₀ x.1 y.1 z.1 w.1 h j,
    Nat.add_mul,Nat.add_add_add_comm]

theorem bundle_mono (x y : Raw p n b (n/k+1))
    (h : ∀ j, (x.1 j).val ≤ (y.1 j).val) (hs : ∀ j, (x.2.1 j).val ≤ (y.2.1 j).val) :
    (index (encode (bundle hk a₀ x)).1).val ≤ (index (encode (bundle hk a₀ y)).1).val := by
  apply index_mono
  intro j
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (packWord_mono hk a₀ x.1 y.1 h j)) (hs j)

end MSSC.RAM.Flow.GridK
