import MSSC.PackFits

/-! Rectangular multiplication with an arbitrary linear right input. -/
namespace MSSC.Pack

variable {X Y Z α β γ : Type} {m : Nat}

/-- Orient the arguments as first matrix, second matrix, output. -/
def rectangle (r c h : Nat) (x : Fin r × Fin h) (y : Fin h × Fin c)
    (z : Fin r × Fin c) : Int :=
  if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

theorem Leading.weighted {I : Type} (xs : List I) (w t : I → Int) (f : I → Int → Int)
    (h : ∀ i ∈ xs, Leading m (t i) (f i)) :
    Leading m (accum xs (fun i => w i*t i))
      (fun q => accum xs (fun i => w i*f i q)) := by
  induction xs with
  | nil =>
    intro q _; exact ⟨0,by simp⟩
  | cons i xs ih =>
    have g := (Leading.const (w i)).mul (h i (by simp))
    rw [Nat.zero_add] at g
    exact g.add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

def Formula.middle {T : X → Y → Z → Int} (F : Formula T)
    (a : α → X) (c : γ → Z) (ys : List Y) (b : β → Y → Int) :
    Formula (fun x y z => accum ys (fun j => b y j * T (a x) j (c z))) where
  Idx := F.Idx
  rows := F.rows
  degree := F.degree
  order := F.order
  left := fun i x => F.left i (a x)
  right := fun i y q => accum ys (fun j => b y j * F.right i j q)
  out := fun i z => F.out i (c z)
  dl := fun i x => F.dl i (a x)
  dr := fun i y => Degree.sum ys (fun j q => b y j * F.right i j q)
    fun j _ => by simpa using (Degree.const 0 (b y j)).mul (F.dr i j)
  dz := fun i z => F.dz i (c z)
  exact := by
    intro x y z q hq
    obtain ⟨e,he⟩ := Leading.weighted ys (b y) (fun j => T (a x) j (c z))
      (fun j q => accum F.rows (fun i => F.left i (a x) q * F.right i j q * F.out i (c z) q))
      (fun j _ => F.exact (a x) j (c z)) q hq
    refine ⟨e,Eq.trans ?_ he⟩
    dsimp only
    simp only [← mul_accum, ← accum_mul]
    rw [accum_swap F.rows ys (fun i j =>
      F.left i (a x) q * (b y j * F.right i j q) * F.out i (c z) q)]
    apply accum_congr
    intro j _
    apply accum_congr
    intro i _
    ac_rfl

theorem sum_one {I : Type} [DecidableEq I] (xs : List I)
    (i : I) (mem : i ∈ xs) (nd : xs.Nodup) (f : I → Int) :
    accum xs (fun j => if j = i then f j else 0) = f i := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [accum_cons]
    by_cases e : a = i
    · subst a
      have zero : accum xs (fun j => if j = i then f j else 0) = 0 := by
        refine Eq.trans (accum_congr (g:=fun _ => 0) ?_) (accum_zero _)
        intro j hj
        rw [ite_eq_right (show j ≠ i from fun hji => absent (hji ▸ hj))]
      rw [zero,ite_eq_left rfl, Int.add_zero]
    · rw [ite_eq_right e,Int.zero_add]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e)) tail

variable {r c h : Nat}

def entries (h c : Nat) := cross (List.finRange h) (List.finRange c)

theorem entries_sum (i : Fin h) (j : Fin c) (b : Fin h × Fin c → Int) :
    accum (entries h c) (fun a => if a = (i,j) then b a else 0) = b (i,j) := by
  unfold entries
  rw [accum_product _ _ (fun u v => if (u,v) = (i,j) then b (u,v) else 0)]
  refine Eq.trans (accum_congr (g:=fun u => if u = i then b (u,j) else 0) ?_)
    (sum_one _ _ (List.mem_finRange i) (List.nodup_finRange h) (fun u => b (u,j)))
  intro u _
  by_cases e : u = i
  · subst u
    simp only [Prod.mk.injEq, true_and,ite_true]
    exact sum_one _ _ (List.mem_finRange j) (List.nodup_finRange c) (fun v => b (i,v))
  · simp [e]

theorem rectangular_sum (i : Fin r × Fin h) (j : Fin r × Fin c) (b : Fin h × Fin c → Int) :
    accum (entries h c) (fun a => b a * rectangle r c h i a j) =
      if i.1 = j.1 then b (i.2,j.2) else 0 := by
  by_cases e : i.1 = j.1
  · rw [ite_eq_left e]
    refine Eq.trans (accum_congr ?_) (entries_sum i.2 j.2 b)
    intro a _
    rcases a with ⟨u,v⟩
    simp [rectangle,e,eq_comm]
    split <;> simp
  · simp [rectangle,e]

/-- The same certificate size applies to arbitrary repeated or signed
entries of the right matrix. The row equality is the only structural test. -/
theorem Formula.restrictMatrix (F : Formula (rectangle r c h))
    (T : X → Y → Z → Int) (a : X → Fin r × Fin h)
    (b : Y → Fin h × Fin c → Int) (d : Z → Fin r × Fin c)
    (eq : ∀ x y z, T x y z = if (a x).1 = (d z).1 then b y ((a x).2,(d z).2) else 0) :
    ∃ G : Formula T, G.rows.length = F.rows.length := by
  have e : T = fun x y z => accum (entries h c)
      (fun j => b y j * rectangle r c h (a x) j (d z)) := by
    funext x y z
    exact (eq x y z).trans (rectangular_sum _ _ _).symm
  subst T
  exact ⟨F.middle a d (entries h c) b, rfl⟩

end MSSC.Pack
