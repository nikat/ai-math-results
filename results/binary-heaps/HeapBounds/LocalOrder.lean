import HeapBounds.Census
import HeapBounds.Sites

/-!
# Restricting a fifteen-key observation to its local order

The coordinates are the free key, the seven input positions of the left
block in array order, then the seven on the right. All internal comparisons
and the descent and ascent across the two blocks are functions of those
fifteen relative ranks. The ambient rank permutation may be arbitrary.
-/

namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven
noncomputable section

def left7 : Fin 7 ↪ Fin 15 where
  toFun j := ⟨j.val + 1,by omega⟩
  inj' := by intro i j h; exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def right7 : Fin 7 ↪ Fin 15 where
  toFun j := ⟨j.val + 8,by omega⟩
  inj' := by intro i j h; exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def localAmbient (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (r : ℕ) : ℕ :=
  if hr : r < 7 then (q (e ((compress e q).symm ⟨r,hr⟩))).val else 0

def localBlock (q : Ranks 15) (e : Fin 7 ↪ Fin 15) : Block :=
  liftBlock (localAmbient q e) (build (array (compress e q)))

def localTest (f : Test) (q : Ranks 15) : ℝ :=
  let a := localBlock q left7
  let b := localBlock q right7
  f (marks a) (marks b) (observe (q 0).val a b)

theorem localBlock_kind (q : Ranks 15) (e : Fin 7 ↪ Fin 15) :
    kind (localBlock q e) = kind (build (array (compress e q))) := rfl

/-- The inverse of compression on the selected coordinates. Extending
it above the interval makes monotonicity unconditional on natural keys. -/
def expand {n : ℕ} (e : Fin 15 ↪ Fin n) (s : Ranks n) (r : ℕ) : ℕ :=
  if hr : r < 15 then (s (e ((compress e s).symm ⟨r,hr⟩))).val else n + r

theorem expand_input {n : ℕ} (e : Fin 15 ↪ Fin n) (s : Ranks n) (j : Fin 15) :
    expand e s (compress e s j).val = (s (e j)).val := by
  simp [expand]

theorem expand_strict {n : ℕ} (e : Fin 15 ↪ Fin n) (s : Ranks n) :
    StrictMono (expand e s) := by
  intro x y h
  unfold expand
  split_ifs with hx hy
  · apply Nat.lt_of_not_ge
    intro hge
    have eq := (compress_le e s ((compress e s).symm ⟨y,hy⟩)
      ((compress e s).symm ⟨x,hx⟩)).mpr hge
    simp only [Equiv.apply_symm_apply,Fin.le_def] at eq
    exact h.not_ge eq
  · exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)
  · omega
  · omega

theorem compress_inside {n : ℕ} (e : Fin 15 ↪ Fin n) (s : Ranks n)
    (u : Fin 7 ↪ Fin 15) (b : Fin 7 ↪ Fin n) (he : ∀ j, e (u j) = b j) :
    compress u (compress e s) = compress b s := by
  apply compress_unique
  intro i j
  rw [compress_le,compress_le,he,he]

private theorem liftBlock_congr (t : Block) (f g : ℕ → ℕ)
    (h : ∀ x ∈ t.keys, f x = g x) : liftBlock f t = liftBlock g t := by
  have hr := h t.root (by simp [Block.keys])
  have ha := h t.first.root (by simp [Block.keys,Triple.keys])
  have hb := h t.first.first (by simp [Block.keys,Triple.keys])
  have hc := h t.first.other (by simp [Block.keys,Triple.keys])
  have hd := h t.other.root (by simp [Block.keys,Triple.keys])
  have he := h t.other.first (by simp [Block.keys,Triple.keys])
  have hf := h t.other.other (by simp [Block.keys,Triple.keys])
  simp only [liftBlock,liftTriple,hr,ha,hb,hc,hd,he,hf]

/-- A uniform relabeling of both sevens restores all seven entries
of each block, not just its root or its mark. -/
theorem seven_local {k : ℕ} (s : Sample k) (e : Fin 15 ↪ Fin (2^k-1))
    (u : Fin 7 ↪ Fin 15) (i : Fin (2^k)) (hi : i.val < 2^k / 8)
    (he : ∀ j, e (u j) = block k i hi j) :
    seven s i = liftBlock (expand e s) (localBlock (compress e s) u) := by
  have hs := compress_inside e s u (block k i hi) he
  rw [seven,dite_eq_left hi,localBlock,hs]
  change liftBlock _ _ = liftBlock (fun r => expand e s (localAmbient (compress e s) u r)) _
  apply liftBlock_congr
  intro r hr
  let π := compress (block k i hi) s
  have lt : r < 7 := by
    have perm := (inputs_sound _ (array_mem π)).2
    exact List.mem_range.mp (((inputs_exact _).mp (array_mem π)).mem_iff.mp
      (perm.mem_iff.mp hr))
  simp only [ambient,localAmbient,hs,dite_eq_left lt,expand_input,he]

private theorem decide_gt {g : ℕ → ℕ} (hg : StrictMono g) (x y : ℕ) :
    decide (g x > g y) = decide (x > y) :=
  decide_eq_decide.mpr hg.lt_iff_lt

theorem ascent_lift {g : ℕ → ℕ} (hg : StrictMono g) (x r : ℕ) (w : Triple) :
    ascent (g x) (g r) (liftTriple g w) = ascent x r w := by
  unfold liftTriple ascent
  dsimp only
  rw [decide_gt hg,← apply_ite g]
  simp only [gt_iff_lt,hg.lt_iff_lt]

private theorem observe_winner {g : ℕ → ℕ} (hg : StrictMono g) (x : ℕ)
    (left : Bool) (t : Block) :
    (let b := liftBlock g t
     let first := b.known || decide (b.first.root > b.other.root)
     let w := if first then b.first else b.other
     Path.mk left first (ascent (g x) b.root w)) =
    (let first := t.known || decide (t.first.root > t.other.root)
     let w := if first then t.first else t.other
     Path.mk left first (ascent x t.root w)) := by
  simp only [liftBlock,show ∀ a, (liftTriple g a).root = g a.root from fun _ => rfl,decide_gt hg]
  split <;> rw [ascent_lift hg]

theorem observe_lift {g : ℕ → ℕ} (hg : StrictMono g) (x : ℕ) (a b : Block) :
    observe (g x) (liftBlock g a) (liftBlock g b) = observe x a b := by
  unfold observe
  simp only [show ∀ t, (liftBlock g t).root = g t.root from fun _ => rfl, decide_gt hg]
  split <;> exact observe_winner hg x _ _

theorem marks_lift (g : ℕ → ℕ) (t : Block) :
    marks (liftBlock g t) = marks t := rfl

/-- The proof uses only the three coordinate equations, so the ambient
choice of array slots plays no role in the local kernel. -/
theorem embedding_test {k : ℕ} {a b : Fin (2^k)} (s : Sample k)
    (e : Fin 15 ↪ Fin (2^k-1)) (ha : a.val < 2^k/8) (hb : b.val < 2^k/8)
    (hl : ∀ j, e (left7 j) = block k a ha j)
    (hr : ∀ j, e (right7 j) = block k b hb j) (f : Test) :
    f (marks (seven s a)) (marks (seven s b))
      (observe (s (e 0)).val (seven s a) (seven s b)) =
    localTest f (compress e s) := by
  rw [seven_local s e left7 a ha hl,seven_local s e right7 b hb hr,
      ← expand_input e s 0,observe_lift (expand_strict e s)]
  rfl

variable {k i : ℕ} {a b : Fin (2^k)} (s : Sample k) (hi : i < 2^k/16)
  (ha : a.val < 2^k/8) (hb : b.val < 2^k/8) (hne : a ≠ b)

theorem sites_left_marks :
    marks (seven s a) = marks (localBlock (compress (sites hi ha hb hne) s) left7) := by
  rw [seven_local s (sites hi ha hb hne) left7 a ha (sites_left hi ha hb hne)]
  rfl

theorem sites_right_marks :
    marks (seven s b) = marks (localBlock (compress (sites hi ha hb hne) s) right7) := by
  rw [seven_local s (sites hi ha hb hne) right7 b hb (sites_right hi ha hb hne)]
  rfl

theorem sites_left_kind :
    kind (seven s a) = kind (localBlock (compress (sites hi ha hb hne) s) left7) :=
  congrArg Marks.index (sites_left_marks s hi ha hb hne)

theorem sites_right_kind :
    kind (seven s b) = kind (localBlock (compress (sites hi ha hb hne) s) right7) :=
  congrArg Marks.index (sites_right_marks s hi ha hb hne)

theorem sites_observe :
    observe (value s (2^k/16+i-1)) (seven s a) (seven s b) =
      let q := compress (sites hi ha hb hne) s
      observe (q 0).val (localBlock q left7) (localBlock q right7) := by
  let e := sites hi ha hb hne
  rw [← freeSite_value s hi,← sites_zero hi ha hb hne,
      seven_local s e left7 a ha (sites_left hi ha hb hne),
      seven_local s e right7 b hb (sites_right hi ha hb hne),
      ← expand_input (sites hi ha hb hne) s 0]
  exact observe_lift (expand_strict e s) _ _ _

/-- Any test on both marks and the entire observed comparison path
reduces to the same function on permutations of fifteen local ranks. -/
theorem sites_test (f : Test) :
    f (marks (seven s a)) (marks (seven s b))
      (observe (value s (2^k/16+i-1)) (seven s a) (seven s b)) =
    localTest f (compress (sites hi ha hb hne) s) := by
  have e := embedding_test s (sites hi ha hb hne) ha hb
    (sites_left hi ha hb hne) (sites_right hi ha hb hne) f
  rwa [sites_zero,freeSite_value] at e

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

