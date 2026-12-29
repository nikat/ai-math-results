import HeapBounds.RadixMove

/-! At the end of one word the direction is forgotten. Pruning must
happen before addition of the two directed weights. -/
namespace HeapBounds.Truncation.Routing.Fast
open Fast.Tree Sparse

theorem keep_eq (a : ℕ) :
    keepN a = if 2^112 / 10^16 ≤ a then a else 0 := by
  simp [keepN,cond_eq_ite]

theorem scalar_leaf (p j : Word) (a : ℕ) :
    hist j (words p (leaf a 0)) = hist j (totalAt p a 0) := by
  by_cases e : a = 0
  · subst a
    simp [words,flatten,leaf,hist,totalAt]
  · have h : Nat.beq a 0 = false := Bool.eq_false_iff.mpr (fun he => e (Nat.beq_eq.mp he))
    simp [words,flatten,leaf,h]

theorem trim_hist (p j : Word) (a : ℕ) (l r : Tree) :
    hist j (words p (trim a l r)) = hist j (words p (node a 0 l r)) := by
  cases l <;> cases r <;> try rfl
  rw [trim,scalar_leaf]
  simp [words,flatten]

theorem outside (p j : Word) (t : Tree) (len : ℕ) (h : len < p.length) :
    hist j ((states p t).map (closeN len)) = 0 := by
  induction t generalizing p with
  | nil => rfl
  | node a b l r il ir =>
    have hl := il (p++[false]) (by simp; omega)
    have hr := ir (p++[true]) (by simp; omega)
    rw [states,flatten,List.map_append,List.map_append,hist_join,hist_join,hl,hr]
    simp [hist,position,closeN,not_le.mpr h]

theorem close_root (p j : Word) (a b len : ℕ) (h : p.length ≤ len) :
    hist j (totalAt p (keepN a + keepN b) 0) =
      hist j ((position p a b).map (closeN len)) := by
  by_cases e : p = j
  · subst j; simp [totalAt,position,hist,closeN,keep_eq,h]
  · simp [totalAt,position,hist,closeN,e]

theorem collect_hist (p j : Word) (t : Tree) (n len : ℕ) (h : p.length + n = len) :
    hist j (words p (collect n t)) = hist j ((states p t).map (closeN len)) := by
  induction t generalizing n p with
  | nil => simp [collect,states,words,flatten]
  | node a b l r il ir =>
    rw [states,flatten,List.map_append,List.map_append,hist_join,hist_join]
    cases n with
    | zero =>
      have hl := outside (p++[false]) j l len (by simp; omega)
      have hr := outside (p++[true]) j r len (by simp; omega)
      rw [collect,scalar_leaf,close_root _ _ _ _ len (by omega),hl,hr,add_zero,add_zero]
    | succ n =>
      have hl := il (p++[false]) n (by simp; omega)
      have hr := ir (p++[true]) n (by simp; omega)
      rw [collect,trim_hist,words,flatten,hist_join,hist_join,hl,hr,
        close_root _ _ _ _ len (by omega)]

theorem drop_close (j : Word) (a : Sparse.Rows State) (len : ℕ) :
    hist j ((Sparse.keep a).map (closeN len)) = hist j (a.map (closeN len)) := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    rcases e with ⟨s,x⟩
    by_cases h : x = 0
    · subst x
      simpa [Sparse.keep,hist,closeN] using ih
    · simp [Sparse.keep,hist,h] at ih ⊢
      rw [ih]

theorem zero_one (m len : ℕ) (p : Word) : oneN m len (p,0) = [] := by
  simp [oneN,Sparse.keep,readN_nil]

theorem process_hist (m len : ℕ) (p j : Word) (x : ℕ) :
    hist j (words [] (process m len p x)) = hist j (oneN m len (p,x)) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_one]
    simp [process,words,flatten]
  have h : Nat.beq x 0 = false := Bool.eq_false_iff.mpr (fun he => hx (Nat.beq_eq.mp he))
  let t := node (x/2) (x/2) nil nil
  let a : Sparse.Rows State := Sparse.keep [((true,[]),x/2), ((false,[]),x/2)]
  have he : a.Perm (Sparse.keep (states [] t)) := by
    apply List.Perm.filter
    exact List.Perm.swap _ _ []
  have hp := (walk_perm m (false :: p) he).map (closeN len)
  have hh : hist j ((readN m (false :: p) a).map (closeN len)) =
      hist j ((Sparse.keep (states [] (walk m (false :: p) t))).map (closeN len)) :=
    (hp.map (fun e : Word × ℕ => if e.1 = j then e.2 else 0)).sum_eq
  rw [drop_close] at hh
  simp only [process,h,Bool.cond_false]
  rw [collect_hist _ _ _ _ len (by simp),oneN]
  simp only [mul_one]
  change _ = hist j (Sparse.keep ((readN m (false :: p) a).map (closeN len)))
  rw [hist_keep,hh]

theorem plus_hist (j p : Word) (t u : Tree) :
    hist j (words p (plus t u)) = hist j (words p t) + hist j (words p u) := by
  induction t generalizing u p with
  | nil => simp [plus,words,flatten]
  | node a b l r il ir =>
    cases u with
    | nil => simp [plus,words,flatten]
    | node c d s t =>
      simp only [words,plus,flatten,hist_join] at *
      rw [il,ir]
      have eq : hist j (totalAt p (a+c) (b+d)) =
          hist j (totalAt p a b) + hist j (totalAt p c d) := by
        by_cases e : p = j <;> simp [hist,totalAt,e]
        omega
      rw [eq]
      ac_rfl

theorem layer_hist (m len : ℕ) (j p : Word) (t : Tree) :
    hist j (words [] (layer m len p t)) =
      hist j ((words p t).flatMap (oneN m len)) := by
  induction t generalizing p with
  | nil => rfl
  | node a b l r il ir =>
    rw [layer,plus_hist,plus_hist,il,ir,process_hist]
    rw [show words p (node a b l r) =
      (p,a+b) :: (words (p++[false]) l ++ words (p++[true]) r) from rfl]
    rw [List.flatMap_cons,List.flatMap_append,hist_join,hist_join]

theorem drop_zero (m len : ℕ) (a : Sparse.Rows Word) :
    (Sparse.keep a).flatMap (oneN m len) = a.flatMap (oneN m len) := by
  induction a with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨p,x⟩
    by_cases h : x = 0
    · subst x
      simpa [Sparse.keep,zero_one] using ih
    · simp [Sparse.keep,h] at ih ⊢
      rw [ih]

def view (t : Tree) := Sparse.keep (words [] t)
def advance (m len : ℕ) (a : Sparse.Rows Word) := packed (a.flatMap (oneN m len))

theorem layer_perm {t : Tree} {a : Sparse.Rows Word} (ha : a.Perm (view t)) (m len : ℕ) :
    (advance m len a).Perm (view (layer m len [] t)) := by
  apply (pack_perm (ha.flatMap_right (oneN m len))).trans
  apply pack _ _ (unique_words _ _)
  intro j
  rw [view,drop_zero,layer_hist]

end HeapBounds.Truncation.Routing.Fast

#print axioms HeapBounds.Truncation.Routing.Fast.layer_perm
