import MSSC.PackRefundScope

/-! Reindex a full scan by the combinatorial key and the two
independent row numbers. The row counts may depend on the key. -/
namespace MSSC.Edition2.Dense
open Pack Block

def dependent {A : Type} {B : A → Type} (xs : List A) (ys : ∀ i, List (B i)) :=
  xs.flatMap fun i => (ys i).map (Sigma.mk i)

theorem Full.dependent {A : Type} {B : A → Type} {xs : List A} {ys : ∀ i, List (B i)}
    (x : Full xs) (y : ∀ i, Full (ys i)) : Full (Dense.dependent xs ys) := by
  constructor
  · rw [Dense.dependent,List.nodup_iff_pairwise_ne,List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      apply (y i).1.imp
      intro a b ne eq
      exact ne (eq_of_heq (Sigma.mk.inj eq).2)
    · apply x.1.imp
      intro a b ne u hu v hv eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact ne (congrArg Sigma.fst eq)
  · rintro ⟨i,a⟩
    exact List.mem_flatMap.mpr ⟨i,x.2 i,List.mem_map.mpr ⟨a,(y i).2 a,rfl⟩⟩

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}

structure Catalogue (v : Pattern p) where
  n : Nat
  rect : Fin n → Rectangle v

namespace Catalogue
variable (w : Catalogue v)

abbrev Row (i : Fin w.n) := Fin (w.rect i).left × Fin (w.rect i).right
abbrev Pair := Σ i, w.Row i
abbrev Occ (v : Pattern p) := v.Place × v.Address × v.Part

def pairs := dependent (List.finRange w.n) (fun i =>
  cross (List.finRange (w.rect i).left) (List.finRange (w.rect i).right))

def put (j : w.Pair) : Occ v :=
  let u := w.rect j.1
  (u.place j.2.1 j.2.2,u.a,u.cut j.2.1 j.2.2)

structure Exact : Prop where
  pos : ∀ i, (w.rect i).a.val ≠ 0
  cover : ∀ c a z, v.active c a → a.val ≠ 0 → ∃ j, w.put j = (c,a,z)
  inj : ∀ i j, w.put i = w.put j → i=j

theorem full : Full w.pairs :=
  (all_fin w.n).dependent fun _ => (all_fin _).cross (all_fin _)

theorem sweep (h : w.Exact) (f : Rectangle.FunctionOn v) :
    (total w.n fun i => (w.rect i).sum f) = v.sweep f := by
  let F := fun j : Occ v =>
    if v.active j.1 j.2.1 ∧ j.2.1.val ≠ 0 then f j.1 j.2.1 j.2.2 else 0
  let G := fun j : w.Pair => f (w.put j).1 (w.put j).2.1 (w.put j).2.2
  have same : (total w.n fun i => (w.rect i).sum f) = accum w.pairs G := by
    rw [pairs,Dense.dependent,Walsh.accum_flat]
    refine total_congr fun i => ?_
    rw [Pack.accum_map,Pack.accum_product _ _ (fun x y => G ⟨i,x,y⟩)]
    rfl
  have all := (all_fin v.cellCount).cross ((all_fin (2^v.t)).cross (all_fin v.cutCount))
  rw [same]
  symm
  apply Eq.trans _ (regroup all w.full F G (fun _ => True) w.put ?_ ?_ ?_ ?_)
  · rw [accum_product _ _ (fun c t => F (c,t))]
    exact total_congr fun c => (accum_product _ _ (fun a z => F (c,a,z))).symm
  · exact fun j _ => ite_eq_left ⟨(w.rect j.1).valid _ _,h.pos j.1⟩
  · exact fun _ e => False.elim (e trivial)
  · rintro ⟨c,a,z⟩ ne
    have good : v.active c a ∧ a.val ≠ 0 := by
      by_cases bad : v.active c a ∧ a.val ≠ 0
      · exact bad
      exact False.elim (ne (ite_eq_right bad))
    obtain ⟨i,eq⟩ := h.cover c a z good.1 good.2
    exact ⟨i,trivial,eq⟩
  · exact fun i j _ _ => h.inj i j

end Catalogue
end MSSC.Edition2.Dense
