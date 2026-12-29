import HeapBounds.DelayedPrice

/-!
# Guard B when x enters the held side

Both insertions use the delayed rule. The second one may create
a pending triple, whose mark agrees with the return used in the
charged kernel.
-/
namespace HeapBounds.HeldVisit.Posterior.UpperU
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Truncation.Concrete
open Boundary (u sevenOf)
open Encoding
noncomputable section

def duu : seven.S := triple.dir u u
def due : seven.S := .inr (.q () u)
def guard (o : fifteen.S) : thirtyOne.S := .inl (.e true (.d duu (sevenOf 2)) o)
def mid (o : fifteen.S) : thirtyOne.S := fifteen.dir o (seven.dir duu (sevenOf 2))
def under (o : fifteen.S) (b : seven.S) : thirtyOne.S :=
  fifteen.dir o (seven.unknown b (sevenOf 2))

def steps (v : Val) (y r t p i : ℕ) :=
  if v y > v r then 5 else if v y > v t then 4 else if v y > v p then 3 else
    if v y > v i then 2 else 1

def outcome (v : Val) (y r t p _i : ℕ) (o : fifteen.S) :=
  if v y > v r then guard o else if v y > v t then mid o
  else if v y > v p then under o duu else under o due

def kept (x t p i j : ℕ) (b a : Heap) :=
  Heap.node x .D (.node t .D (.node p .U (.tip i) (.tip j)) b) a

theorem finish_guard {v : Val} {x y t p i j : ℕ} (a b c : Heap)
    (ha : read7 a = sevenOf 2) (hb : read3 b = u)
    (one : v i ≤ v p) (two : v p ≤ v t) (three : v t < v c.root)
    (distinct : v y ≠ v c.root) :
    Gives v (guardFill y true (kept x t p i j b a) c)
      (steps v y c.root t p i) (outcome v y c.root t p i (read15 c)) := by
  unfold steps outcome guardFill kept
  simp only [ordinary,expose,atTriple,ascent,Heap.set,Bool.true_and,
    Bool.not_false,ite_false,ite_true,Bool.false_eq_true]
  by_cases g : v y > v c.root
  · have r := lt_trans three g
    have w := lt_of_le_of_lt two r
    have l := lt_of_le_of_lt one w
    rw [ite_eq_left g,ite_eq_left g]
    apply Gives.gt l
    apply Gives.gt w
    apply Gives.gt r
    apply Gives.le (not_lt.mpr g.le)
    by_cases yx : v y > v x
    · apply Gives.gt yx
      apply Gives.pure
      change (Sum.inl (.e true (.d (triple.dir u (read3 b)) (read7 a)) (read15 c)) : thirtyOne.S) = _
      rw [ha,hb]
      rfl
    · apply Gives.le yx
      apply Gives.pure
      change (Sum.inl (.e true (.d (triple.dir u (read3 b)) (read7 a)) (read15 c)) : thirtyOne.S) = _
      rw [ha,hb]
      rfl
  rw [ite_eq_right g,ite_eq_right g]
  by_cases r : v y > v t
  · have w := lt_of_le_of_lt two r
    have l := lt_of_le_of_lt one w
    rw [ite_eq_left r,ite_eq_left r]
    apply Gives.gt l
    apply Gives.gt w
    apply Gives.gt r
    apply Gives.gt (show v c.root > v y by omega)
    apply Gives.pure
    change fifteen.dir (read15 c) (seven.dir (triple.dir u (read3 b)) (read7 a)) = _
    rw [ha,hb]
    rfl
  rw [ite_eq_right r,ite_eq_right r]
  by_cases w : v y > v p
  · have l := lt_of_le_of_lt one w
    rw [ite_eq_left w,ite_eq_left w]
    apply Gives.gt l
    apply Gives.gt w
    apply Gives.le r
    apply Gives.pure
    change fifteen.dir (read15 c) (seven.unknown (triple.dir u (read3 b)) (read7 a)) = _
    rw [ha,hb]
    rfl
  rw [ite_eq_right w,ite_eq_right w]
  by_cases l : v y > v i
  · rw [ite_eq_left l]
    apply Gives.gt l
    apply Gives.le w
    apply Gives.pure
    change fifteen.dir (read15 c) (seven.unknown (.inr (.q () (read3 b))) (read7 a)) = _
    rw [ha,hb]
    rfl
  · rw [ite_eq_right l]
    apply Gives.le l
    apply Gives.pure
    change fifteen.dir (read15 c) (seven.unknown (.inr (.q () (read3 b))) (read7 a)) = _
    rw [ha,hb]
    rfl

variable {v : Val} {t b : Block} {x y : ℕ} {c : Heap} {h : Log}

def expense (v : Val) (y : ℕ) (c : Heap) (w : Block) :=
  let a := Six.selected w.first w.other v
  steps v y c.root w.root a.root a.first + 5

def returns (v : Val) (y : ℕ) (c : Heap) (w : Block) :=
  let a := Six.selected w.first w.other v
  outcome v y c.root w.root a.root a.first (read15 c)

theorem inserted (ht : kind t = 2) (hb : kind b = 2)
    (orig : BEdges h t) (ok : ∀ e ∈ h, Shuffle.Answers v e)
    (xc : v x > v c.root) (ct : v c.root > v t.root) (yc : v y ≠ v c.root) :
    Gives v (partnerInsert x y true c t b) (expense v y c t) (returns v y c t) := by
  obtain ⟨lo,l,r⟩ := UpperT.two _ ht
  have under := lt_trans ct xc
  have keep := UpperT.read_two _ hb
  unfold partnerInsert expense returns Six.selected
  simp only [Heap.seven,lo,Heap.triple,l,r,ordinary,expose,atTriple,ascent,
    Bool.true_and,Bool.not_false,ite_false,Bool.false_eq_true]
  by_cases w : v t.first.root > v t.other.root
  · have a := Adaptive.Above.le orig.l.l ok
    have d := Adaptive.Above.le orig.fl ok
    have f := lt_of_le_of_lt d under
    rw [ite_eq_left w]
    apply Gives.gt w
    apply Gives.gt (lt_of_le_of_lt a f)
    apply Gives.gt f
    apply Gives.gt under
    apply Gives.gt xc
    apply finish_guard _ _ _ _ _ a d ct yc
    · exact keep
    · rfl
  · have a := Adaptive.Above.le orig.r.l ok
    have d := Adaptive.Above.le orig.fr ok
    have f := lt_of_le_of_lt d under
    rw [ite_eq_right w]
    apply Gives.le w
    apply Gives.gt (lt_of_le_of_lt a f)
    apply Gives.gt f
    apply Gives.gt under
    apply Gives.gt xc
    apply finish_guard _ _ _ _ _ a d ct yc
    · exact keep
    · rfl

open Finset

def price (z : Staged) (o : fifteen.S) (f : thirtyOne.S → ℝ) (σ : Ranks 31) :=
  if value σ z.y > value σ z.ready.root then 10 + f (guard o)
  else if value σ z.y > value σ z.held.win.root then 9 + f (mid o)
  else Six.delayReward z.held.win z.y (8 + f (under o duu))
    (7 + f (under o due)) (6 + f (under o due)) σ

def call (z : Staged) (c : Heap) :=
  partnerInsert z.x z.y true c z.held.win z.held.alt

variable {i : Inventory31} {z : Staged} (lab : i.labels.Perm (List.range 31))
  {σ : Ranks 31} (e : Executes i.make (value σ) h z) (U : Prepared z h)

include U in
theorem different (τ : Ranks 31) : value τ z.y ≠ value τ z.ready.root := by
  have m : z.ready.root ∈ z.held.keys ++ z.ready.keys :=
    List.mem_append_right _ List.mem_cons_self
  have n := List.mem_cons_of_mem z.x m
  have small : z.ready.root < 31 := List.mem_range.mp
    (U.labels.mem_iff.mp (List.mem_cons_of_mem z.y n))
  have a : z.y < 31 := List.mem_range.mp (U.labels.mem_iff.mp List.mem_cons_self)
  intro eq
  rw [value,value,dite_eq_left a,dite_eq_left small] at eq
  have u : z.y = z.ready.root := congrArg Fin.val (τ.injective (Fin.ext eq))
  exact (List.nodup_cons.mp (U.labels.symm.nodup List.nodup_range)).1 (u.symm ▸ n)

theorem physical_cost (alt : kind z.held.alt = 2) (win : kind z.held.win = 2)
    (label : c.root = z.ready.root) {τ : Ranks 31}
    (ht : τ ∈ high (onU (U.frame (reach e U stop))) z.x z.ready.root)
    (reached : ∀ k, (ordinaryOrder z k).run (value τ) = (call z c k).run (value τ))
    (f : thirtyOne.S → ℝ) :
    rate (call z c finish) (marked lab f) τ = price z (read15 c) f τ := by
  obtain ⟨on,above⟩ := mem_filter.mp ht
  obtain ⟨path,w⟩ := (onU_mem _ _).mp on
  obtain ⟨_,run,_⟩ := same_marked lab e U path
  have r : value τ c.root > value τ z.held.win.root := by rw [label]; exact w
  have t : value τ z.x > value τ c.root := by rw [label]; exact above
  have ne : value τ z.y ≠ value τ c.root := by rw [label]; exact different U τ
  have g := inserted win alt (U.held_part.first.sub (fun _ he => (List.mem_filter.mp he).1))
    (follows (replay_build lab e path)) t r ne
  have m : read31 (actualRun lab τ).output = returns (value τ) z.y c z.held.win := by
    classical
    let target := returns (value τ) z.y c z.held.win
    let k := fun i : thirtyOne.S => if i = target then Tree.nil else leaf 0
    have a := g.mark k
    change (call z c _).run _ = _ at a
    rw [← reached,run.out,Prog.run] at a
    by_contra n
    change read31 (actualRun lab τ).output ≠ target at n
    change k (read31 (actualRun lab τ).output) = k target at a
    simp [k,n,leaf] at a
  rw [rate,marked,m]
  have y : (call z c finish).cost (value τ) = expense (value τ) z.y c z.held.win := g.cost
  rw [y]
  unfold expense returns price Six.delayReward Six.delayed steps outcome
  simp only [label]
  split_ifs <;> norm_num

end
end HeapBounds.HeldVisit.Posterior.UpperU
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.physical_cost
