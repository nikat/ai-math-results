import MSSC.OrbitCore

/-! A common outer restriction suffices to share the orbit reduction,
grouping and shifted input labels across all splits. The individual
validity tests and the mask values on inner slots may differ. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering Covering.Bundle MosaicK GridK Kron DonorK

variable {n t : Nat}

theorem free_solve_congr (S : Fin n → Bool)
    (A B : Mask.Addr t → Fin n → Bool) (same : ∀ a j, S j = true → A a j = B a j)
    (I I' : Fin n → Bool) (agree : ∀ j, S j = true → I j = I' j) :
    free S A = free S B ∧ solve S A I = solve S B I' := by
  induction t generalizing S I I' with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have colEq (j) (hj : S j = true) : col A j = col B j := same _ j hj
    have restEq (a j) (hj : S j = true) : rest A a j = rest B a j := same _ j hj
    have piv : pivot S (col A) = pivot S (col B) := by
      unfold pivot
      apply congrArg (fun f => (List.finRange n).find? f)
      funext j
      cases hs : S j with
      | false => rfl
      | true => rw [colEq j hs]
    rw [free,free,solve,solve,←piv]
    cases hp : pivot S (col A) with
    | none =>
      obtain ⟨hf,hs⟩ := ih S (rest A) (rest B) restEq I I' agree
      exact ⟨hf,congrArg (Mask.Addr.cons false) hs⟩
    | some p =>
      have on := (pivot_some S (col A) hp).1
      have sub (j) (hj : clear S p j = true) : S j = true :=
        ((Bool.and_eq_true _ _).mp hj).1
      have red (a j) (hj : clear S p j = true) : reduced A p a j = reduced B p a j := by
        rw [reduced,reduced,restEq a p on,same _ j (sub j hj)]
      have adj (j) (hj : clear S p j = true) :
          adjust I (col A) p j = adjust I' (col B) p j := by
        rw [adjust,adjust,agree p on,agree j (sub j hj),colEq j (sub j hj)]
      obtain ⟨hf,hs⟩ := ih (clear S p) _ _ red _ _ adj
      refine ⟨hf,?_⟩
      simp only [hs,agree p on,restEq _ p on]

theorem free_congr (S : Fin n → Bool) (A B : Mask.Addr t → Fin n → Bool)
    (same : ∀ a j, S j = true → A a j = B a j) :
    free S A = free S B :=
  (free_solve_congr S A B same S S (fun _ _ => rfl)).1

theorem solve_congr (S : Fin n → Bool) (A B : Mask.Addr t → Fin n → Bool)
    (same : ∀ a j, S j = true → A a j = B a j)
    (I I' : Fin n → Bool) (agree : ∀ j, S j = true → I j = I' j) :
    solve S A I = solve S B I' :=
  (free_solve_congr S A B same I I' agree).2

variable (F : Fin n → Bool) {A B : Mask.Addr t → Fin n → Bool}
    (same : ∀ a j, F j = true → A a j = B a j) (J : Index n)

include same

theorem free_active_congr : free (active F J) A = free (active F J) B :=
  free_congr _ _ _ fun a j hj => same a j ((Bool.and_eq_true _ _).mp hj).1

variable (la : Mask.LinearMask A) (lb : Mask.LinearMask B) (va vb : Index n → Bool)
local notation "D₁" => MapSpec.mk t A la va
local notation "D₂" => MapSpec.mk t B lb vb

theorem shiftFor_congr (l l' : Join.Label n) (eq : l.1 = l'.1) :
    shiftFor F D₁ J l = shiftFor F D₂ J l' :=
  solve_congr (active F J) A B (fun a j hj => same a j ((Bool.and_eq_true _ _).mp hj).1)
    _ _ (fun j _ => congrArg (fun e => bitsOf e j) eq)

theorem rows_congr : rows F D₁ J = rows F D₂ J :=
  congrArg reps (free_active_congr F same J)

theorem groups_congr (R m : Nat) : groups F D₁ J R m = groups F D₂ J R m :=
  congrArg (pools (R^m)) (rows_congr F same J la lb va vb)

theorem base_congr (γ : Mask.Addr t) (l : Join.Label n) :
    base F D₁ γ l = base F D₂ γ l := by
  unfold base
  apply congrArg mask
  funext j
  cases hs : F j with
  | false => rfl
  | true => simp only [pivotBit,same γ j hs]

theorem recover_congr (a : Head n t) :
    MosaicK.recover F D₁ J a = MosaicK.recover F D₂ J a := by
  unfold MosaicK.recover
  apply congrArg mask
  funext j
  cases hs : F j with
  | false => rfl
  | true => simp only [same a.1 j hs]

variable (pool : List (Index n)) (ok : Index n → Bool)

theorem heads_congr : heads F D₁ J pool ok = heads F D₂ J pool ok := by
  unfold heads
  apply congrArg (List.filter (fun a : Head n t => ok a.2))
  apply List.map_congr_left
  intro a _
  exact Prod.ext rfl (recover_congr F same J la lb va vb a)

variable (outer : ∀ E ∈ pool, outerMask F E = E) (nd : pool.Nodup) (P : Pieces n F J)

theorem parts_congr :
    parts F D₁ J pool ok outer nd P = parts F D₂ J pool ok outer nd P := by
  unfold parts
  congr 1
  exact heads_congr F same J la lb va vb pool ok

theorem code_congr {u v b m d w : Nat}
    (label : Index n → Mask.Addr t → Word u m)
    (first : Index n → Word v m) (second : Index n → Word b m)
    (loc : Fin d → Fin w → Option (Fin n))
    (off : ∀ i k j, loc i k = some j → F j = false) :
    code F D₁ J pool ok outer nd P label first second loc off =
      code F D₂ J pool ok outer nd P label first second loc off := by
  have tagEq :
      (fun a : Head n t => label (MosaicK.recover F D₁ J a) a.1) =
      (fun a : Head n t => label (MosaicK.recover F D₂ J a) a.1) := by
    funext a
    rw [recover_congr F same J la lb va vb a]
  unfold code
  congr 1
  exact parts_congr F same J la lb va vb pool ok outer nd P

end MSSC.RAM.Flow.OrbitK
