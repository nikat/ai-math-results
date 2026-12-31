import MSSC.PackDenseExecute
import MSSC.PackPairing

/-! Regroup a signed sum by a partial bijection. Zero summands
outside the accepted relation do not require dummy indices. -/
namespace MSSC.Edition2.Dense
open Pack

variable {A B : Type}

def Full (xs : List A) := xs.Nodup ∧ ∀ x, x ∈ xs

theorem all_fin (n : Nat) : Full (List.finRange n) :=
  ⟨List.nodup_finRange _,fun _ => List.mem_finRange _⟩

theorem Full.cross {xs : List A} {ys : List B} (a : Full xs) (b : Full ys) :
    Full (Pack.cross xs ys) := by
  constructor
  · rw [Pack.cross,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact b.1.imp fun ne h => ne (congrArg Prod.snd h)
    · apply a.1.imp
      intro x y ne s hs t ht eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      exact ne (congrArg Prod.fst eq)
  · rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,a.2 _,List.mem_map.mpr ⟨y,b.2 _,rfl⟩⟩

theorem absent (xs : List A) (f : A → Int) (h : ∀ x ∈ xs, f x = 0) : accum xs f = 0 :=
  (accum_congr h).trans (accum_zero _)

theorem singleton {xs : List A} (nd : xs.Nodup) (f : A → Int)
    (y : A) (mem : y ∈ xs) (h : ∀ x, f x ≠ 0 → x=y) : accum xs f = f y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rw [accum_cons]
    rcases List.mem_cons.mp mem with rfl|e
    · rw [absent xs f fun t ht => by
        by_cases q : f t = 0
        · exact q
        · exact False.elim (no ((h t q) ▸ ht)),Int.add_zero]
    · rw [ih ok e,show f x=0 by
        by_cases q : f x = 0
        · exact q
        · exact False.elim (no ((h x q).symm ▸ e)),Int.zero_add]

theorem regroup {xs : List A} {ys : List B} (full : Full xs) (all : Full ys)
    (f : A → Int) (g : B → Int) (ok : B → Prop) (put : B → A)
    (hit : ∀ b, ok b → f (put b) = g b)
    (drop : ∀ b, ¬ok b → g b = 0)
    (cover : ∀ a, f a ≠ 0 → ∃ b, ok b ∧ put b = a)
    (inj : ∀ b c, ok b → ok c → put b = put c → b=c) :
    accum xs f = accum ys g := by
  classical
  let h := fun a b => if ok b ∧ put b = a then g b else 0
  have L (a : A) : f a = accum ys (h a) := by
    by_cases z : f a = 0
    · rw [z]
      symm
      apply absent
      intro b _
      unfold h
      split
      next e => rw [← hit b e.1,e.2,z]
      next => rfl
    obtain ⟨b,hb,rfl⟩ := cover a z
    have eq : ∀ c, h (put b) c ≠ 0 → c=b := by
      intro c hc
      unfold h at hc
      split at hc
      next e => exact inj c b e.1 hb e.2
      next => contradiction
    rw [singleton all.1 _ _ (all.2 b) eq,hit b hb]
    simp [h,hb]
  have R (b : B) : g b = accum xs (fun a => h a b) := by
    by_cases e : ok b
    · rw [singleton full.1 _ _ (full.2 (put b)) (by
        intro a t
        unfold h at t
        split at t
        next u => exact u.2.symm
        next => contradiction)]
      simp [h,e]
    · simp [h,e,drop b e]
  exact (accum_congr (fun a _ => L a)).trans
    ((accum_swap xs ys h).trans (accum_congr fun b _ => (R b).symm))

theorem of_fn {n : Nat} (f : Fin n → A) :
    List.ofFn f = (List.finRange n).map f := by
  apply List.ext_getElem (by simp)
  intro i _ _
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_finRange]
  rfl

end MSSC.Edition2.Dense
