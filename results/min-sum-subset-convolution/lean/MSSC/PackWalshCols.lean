import MSSC.PackWalshDual

/-! The output alphabet is also the frequency alphabet. Summing over
one split and second set leaves exactly its active subsets. -/
namespace MSSC.Pack.Walsh
open Covering RAM.Flow RAM.Flow.LetterK
variable {s r : Nat} {X Y : Type}

theorem accum_flat (xs : List X) (g : X → List Y) (f : Y → Int) :
    accum (xs.flatMap g) f = accum xs (fun i => accum (g i) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,accum_append,ih,accum_cons]

abbrev Col (s r : Nat) := Fin r × Index s × Index s
abbrev same (p q : Col s r) := p.1 = q.1 ∧ p.2.1=q.2.1

def active (L : Spec s r) (c : Col s r) (i : Fin s) :=
  L.field c.1 i && !bitsOf c.2.1 i

theorem active_mem (L : Spec s r) (p : Col s r) (h : p ∈ L.zs) :
    p.2.1 ∈ slice L.q (L.field p.1) ∧
      (∀ i, bitsOf p.2.2 i = true → active L p i = true) := by
  obtain ⟨u,v,w⟩ := (mem_choices L.field L.q p.1 p.2.1 p.2.2).mp h
  exact ⟨(mem_slice ..).mpr ⟨u,v⟩,fun i hi => by simp [active,(w i hi).1,(w i hi).2]⟩

theorem active_size (L : Spec s r) (p : Col s r) (h : p ∈ L.zs) :
    OrbitK.wt (active L p) = L.h-L.q := by
  obtain ⟨u,v,_⟩ := (mem_choices L.field L.q p.1 p.2.1 p.2.2).mp h
  have e : ∀ xs : List (Fin s), xs.countP (active L p) + xs.countP (bitsOf p.2.1) =
      xs.countP (L.field p.1) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.countP_cons,List.countP_cons,List.countP_cons]
      cases b : bitsOf p.2.1 i with
      | false => simp [active,b]; omega
      | true => simp [active,b,u i b]; omega
  have g : OrbitK.wt (active L p) + OrbitK.wt (bitsOf p.2.1) = OrbitK.wt (L.field p.1) := e _
  rw [v,L.uniform] at g
  exact Nat.eq_sub_of_add_eq g

theorem restrict_cols (L : Spec s r) (p : Col s r) (h : p ∈ L.zs)
    (f : Col s r → Int) :
    accum L.zs (fun u => if u.1=p.1 ∧ u.2.1=p.2.1 then f u else 0) =
      accum (OrbitK.reps (active L p)) (fun i => f (p.1,p.2.1,i)) := by
  let g := fun (i : Fin r) (j : Index s) =>
    accum (OrbitK.reps (fun k => L.field i k && !bitsOf j k)) (fun k => f (i,j,k))
  let q := fun i => accum (slice L.q (L.field i)) (fun j => if j=p.2.1 then g i j else 0)
  unfold Spec.zs choices
  rw [accum_flat]
  refine Eq.trans (accum_congr (g:=fun i => if i=p.1 then q i else 0) ?_) ?_
  · intro i _
    rw [accum_flat]
    by_cases e : i=p.1
    · rw [ite_eq_left e]
      apply accum_congr
      intro j _
      rw [accum_map]
      by_cases b : j=p.2.1 <;> simp [e,b,g]
    · simp [accum_map,e]
  · rw [sum_one _ _ (List.mem_finRange _) (List.nodup_finRange _) q]
    exact sum_one _ _ (active_mem L p h).1 (slice_nodup ..) (g p.1)

end MSSC.Pack.Walsh
