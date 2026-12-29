import HeapBounds.OrderDraw

/-! A marked group is represented by an order on original labels.
A root dominates all labels in its subtree. Two subgroups written
side by side have no further comparison across them. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


inductive Forest where
  | empty
  | top (x : ℕ) (t : Forest)
  | pair (t u : Forest)
  deriving Inhabited

namespace Forest

def keys : Forest → Word
  | .empty => []
  | .top x t => x :: t.keys
  | .pair t u => t.keys ++ u.keys

def holds : Forest → Val → Prop
  | .empty,_ => True
  | .top x t,v => Higher v x t.keys ∧ t.holds v
  | .pair t u,v => t.holds v ∧ u.holds v

def size (t : Forest) := t.keys.length

@[simp] theorem size_empty : size .empty = 0 := rfl
@[simp] theorem size_top (x : ℕ) (t : Forest) : size (.top x t) = t.size + 1 := rfl
@[simp] theorem size_pair (t u : Forest) : size (.pair t u) = t.size + u.size :=
  List.length_append

theorem localTo : ∀ t : Forest, LocalTo t.keys t.holds
  | .empty => fun _ _ _ => Iff.rfl
  | .pair t u => t.localTo.both u.localTo
  | .top x t => t.localTo.top x

def count : Forest → ℕ
  | .empty => 1
  | .top _ t => t.count
  | .pair t u => t.count * u.count * (t.size + u.size).choose t.size

theorem positive (t : Forest) : 0 < t.count := by
  induction t with
  | empty => decide
  | top _ _ ih => exact ih
  | pair _ _ ih ig => exact Nat.mul_pos (Nat.mul_pos ih ig) (Nat.choose_pos (Nat.le_add_right _ _))

def extensions (t : Forest) := familyOf t.keys t.holds

theorem top_card {x : ℕ} {t : Forest} (n : (x :: t.keys).Nodup) :
    (extensions (.top x t)).card = t.extensions.card := by
  let T := familyOf (x :: t.keys) (fun v => Higher v x t.keys ∧ t.holds v)
  have eq : residual T x = t.extensions := by
    ext w
    rw [mem_residual,Draw.mem,extensions,Draw.mem]
    constructor
    · rintro ⟨p,_,m⟩
      have j := Draw.sorted_place (p.symm.nodup n)
      exact ⟨p.cons_inv,(Draw.same p.cons_inv j.tail (Draw.sorted_place (List.nodup_cons.mp
        (p.symm.nodup n)).2) t.localTo).mp m⟩
    · rintro ⟨p,m⟩
      have i := p.cons x
      have j := Draw.sorted_place (i.symm.nodup n)
      exact ⟨i,(head_iff_higher j i).mp rfl,(Draw.same p (Draw.sorted_place
        (List.nodup_cons.mp (i.symm.nodup n)).2) j.tail t.localTo).mp m⟩
  have h : Top T x := Draw.front n fun _ h => h.1
  change T.card = _
  rw [← eq,← head_card,filter_true_of_mem h]

theorem count_eq {t : Forest} (nd : t.keys.Nodup) : t.extensions.card = t.count := by
  induction t with
  | empty => simp [count,extensions,familyOf,keys,holds]
  | top x t ih => rw [top_card nd,ih (List.nodup_cons.mp nd).2]; rfl
  | pair t u ih ig =>
    change (familyOf (t.keys ++ u.keys) (fun v => t.holds v ∧ u.holds v)).card = _
    rw [Draw.both nd t.localTo u.localTo,
      card_pool (Draw.shape (tag_on t.keys)) (Draw.shape (tag_off (Draw.disjoint nd)))]
    exact congrArg (· * (t.size + u.size).choose t.size) (congrArg₂ (· * ·)
      (ih (List.nodup_append.mp nd).1) (ig (List.nodup_append.mp nd).2.1))

def ranks (n : ℕ) (t : Forest) := Finset.univ.filter fun σ : Ranks n => t.holds (value σ)

variable {n : ℕ} {t : Forest}

theorem mem {σ : Ranks n} : σ ∈ ranks n t ↔ t.holds (value σ) := by simp [ranks]

theorem image (p : t.keys.Perm (List.range n)) :
    (ranks n t).image word = t.extensions := by
  ext w
  rw [mem_image]
  constructor
  · rintro ⟨σ,h,rfl⟩
    exact (Draw.ok t.localTo (sorted_word σ)).mpr ⟨(word_perm σ).trans p.symm,mem.mp h⟩
  · intro h
    obtain ⟨σ,rfl⟩ := word_surjective ((Draw.mem.mp h).1.trans p)
    exact ⟨σ,mem.mpr ((Draw.ok t.localTo (sorted_word σ)).mp h).2,rfl⟩

theorem card (p : t.keys.Perm (List.range n)) : (ranks n t).card = t.count := by
  rw [← count_eq (p.symm.nodup List.nodup_range),← image p,
    card_image_of_injective _ (word_injective n)]

end Forest

end
end HeapBounds.Upper
