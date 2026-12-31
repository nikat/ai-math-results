import MSSC.PackEvidenceTag

/-! Access the original signed inputs and bit tests without
materializing a permuted copy. All three lookups use the same tape. -/
namespace MSSC.Edition2
open RAM RAM.Flow Covering Dense

variable {g : Nat} {I : Type} {S : Scope I} {q : I → Tape g}

theorem Live.view {J : Type} {D : Scope J} {p : J → I}
    (h : Live S q) (ctx : View S D p) : Live D (fun i => q (p i)) := by
  refine ⟨fun i => (ctx.size i).trans (h.size _),?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨a,eq⟩ := h.dimReg
    exact ⟨ctx.var a,fun i => (ctx.arg i a).trans (eq _)⟩
  · obtain ⟨a,eq⟩ := h.bitReg
    exact ⟨ctx.var a,fun i => (ctx.arg i a).trans (eq _)⟩
  · obtain ⟨a,eq⟩ := h.offReg
    exact ⟨ctx.var a,fun i => (ctx.arg i a).trans (eq _)⟩
  · intro i
    rw [ctx.high]
    exact h.room _
  · intro i j
    rw [ctx.data]
    exact h.rows _ _
  · intro i j
    rw [ctx.data]
    exact h.left _ _
  · intro i j
    rw [ctx.data]
    exact h.right _ _

namespace Evidence
variable (r : Roles) (e d : Nat) (h : Live S q)

private theorem indicator {v : I → Int} (x : Read S v) (k : Int) :
    Read S (fun i => if v i = k then 1 else 0) := by
  let u := Read.literal S k
  let z := Read.literal S 0
  apply ((x.sub u).ifPos z ((u.sub x).ifPos z (Read.literal S 1))).congr
  intro i
  split <;> split <;> first | omega | split <;> omega

include h

theorem read_slot {z : ∀ i, Index (q i).n} (idx : Reads S (fun i => (z i).val)) :
    Reads S (fun i => (slot r (z i)).val) := by
  unfold slot
  by_cases a : r.tof 2 = 0
  · simp only [a,ite_true]; exact h.comp (i:=z) idx
  · simp only [ite_eq_right a]
    by_cases u : r.tof 2 = 1
    · simp only [u,ite_true]; exact h.comp (i:=z) idx
    · simp only [ite_eq_right u]; exact idx

theorem read_factor (c : Tint) {z : ∀ i, Index (q i).n}
    (idx : Reads S (fun i => (z i).val)) :
    Read S (fun i => coefficients (q i) e d c (z i)) := by
  rcases (show ∀ c : Tint, c = 0 ∨ c = 1 ∨ c = 2 by decide) c with rfl|rfl|rfl
  · exact indicator (h.role (i:=z) idx 0).2 ↑e
  · exact indicator (h.role (i:=z) idx 1).2 ↑d
  · exact Read.literal _ 1

theorem sources :
    Parcel.Source S (fun i => (q i).n) (fun i => X (q i) r e d) ∧
    Parcel.Source S (fun i => (q i).n) (fun i => Y (q i) r e d) ∧
    Parcel.Source S (fun i => (q i).n) (fun i => Z (q i) r e d) := by
  refine ⟨?_,?_,?_⟩
  · intro J D p ctx j idx lt
    let x : ∀ i, Index (q (p i)).n := fun i => ⟨j i,lt i⟩
    have live := h.view ctx
    simp only [X,extend,dite_eq_left,lt]
    exact ⟨(live.roles (i:=x) idx r).1,read_factor e d live (r.inv 0) (z:=x) idx⟩
  · intro J D p ctx j idx lt
    let x : ∀ i, Index (q (p i)).n := fun i => ⟨j i,lt i⟩
    have live := h.view ctx
    simp only [Y,extend,dite_eq_left,lt]
    exact ⟨(live.roles (i:=x) idx r).2.1,read_factor e d live (r.inv 1) (z:=x) idx⟩
  · intro J D p ctx j idx lt
    let x : ∀ i, Index (q (p i)).n := fun i => ⟨j i,lt i⟩
    have live := h.view ctx
    simp only [Z,extend,dite_eq_left,lt]
    exact ⟨(live.roles (i:=x) idx r).2.2,
      read_factor e d live (r.inv 2) (z:=fun i => complement (x i)) (live.comp (i:=x) idx)⟩

end Evidence
end MSSC.Edition2
