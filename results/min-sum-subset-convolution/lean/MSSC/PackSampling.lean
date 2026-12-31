import MSSC.PackStep

/-! Geometric samples suffice for interpolation modulo a chosen power.
Raising the outer sampling parameter avoids common denominators. -/
namespace MSSC.Pack
variable {α : Type} {n d : Nat}

theorem Degree.times (xs : List α) (f : α → Int → Int) (h : ∀ i ∈ xs, Degree d (f i)) :
    Degree (xs.length*d) (fun q => Pack.times xs (fun i => f i q)) := by
  induction xs with
  | nil => exact Degree.const _ 1
  | cons i xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (h i (by simp)).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem Degree.pow {f : Int → Int} (h : Degree d f) (n : Nat) :
    Degree (n*d) (fun q => (f q)^n) := by
  induction n with
  | zero => simp only [Int.pow_zero]; exact Degree.const _ 1
  | succ n ih =>
    simp only [Int.pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem Degree.pure (i : Nat) (h : i ≤ d) : Degree d (fun q => q^i) := by
  simpa using monomial i 1 h

theorem Degree.line : Degree 1 (fun q => q) := by
  simpa [Int.pow_one] using pure 1 (Nat.le_refl 1)

theorem Linear.weighted (xs : List α) (w : α → Int) :
    Linear 0 (fun _ (f : α → Int) => accum xs (fun i => w i * f i)) :=
  Linear.sum xs (fun i _ f => w i * f i)
    (fun i _ => Linear.scale (Degree.const 0 (w i)) (Linear.probe i))

def sample (n j : Nat) (q x : Int) :=
  accum (List.range n) (fun i => dual n i j q * x^i)

theorem sample_degree {g : Int → Int} (hg : Degree d g) (n j b : Nat) :
    Degree (b*(2*(n*n))+n*d) (fun q => sample n j (q^b) (g q)) := by
  apply Degree.sum (List.range n) (fun i q => dual n i j (q^b) * g q ^ i)
  intro i hi
  exact ((dual_degree n i j).raise b).mul
    ((hg.pow i).mono (Nat.mul_le_mul_right d (Nat.le_of_lt (List.mem_range.mp hi))))

theorem sample_monomial (q x : Int) (hq : 0 < q) (i : Nat) (hi : i < n) :
    ∃ e, accum (List.range (n+1)) (fun j => (q^j)^i * sample n j q x) =
      q^(n*n) * (x^i + q*e) := by
  have h := (Linear.weighted (List.range n) (fun k => x^k)).lift q (q^(n*n)) q
    (fun k => accum (List.range (n+1)) (fun j => q^(j*i) * dual n k j q))
    (fun k => if i=k then 1 else 0) (fun k => dual_apply n k i hi q hq)
  obtain ⟨e,he⟩ := h
  have f : accum (List.range n) (fun k => x^k * (if i = k then 1 else 0)) = x^i := by
    refine Eq.trans (accum_congr ?_) (sum_one _ _ (List.mem_range.mpr hi) List.nodup_range
      (fun k => x^k))
    intro k _
    by_cases hki : k = i <;> simp [hki,Ne.symm]
  rw [f] at he
  refine ⟨e,Eq.trans ?_ he⟩
  simp only [sample,← mul_accum,Int.pow_mul]
  rw [accum_swap (List.range (n+1)) (List.range n)
    (fun j k => (q^j)^i * (dual n k j q * x^k))]
  apply accum_congr
  intro k _
  apply accum_congr
  intro j _
  ac_rfl

theorem sample_poly (q x : Int) (hq : 0 < q) {f : Int → Int}
    (hd : Degree d f) (hn : d < n) :
    ∃ e, accum (List.range (n+1)) (fun j => f (q^j) * sample n j q x) =
      q^(n*n) * (f x + q*e) := by
  obtain ⟨a,rfl⟩ := hd
  let u := List.range (d+1)
  let p := fun i => accum (List.range (n+1)) (fun j => (q^j)^i * sample n j q x)
  have h : ∀ xs : List Nat, (∀ i ∈ xs, i < n) →
      ∃ e, accum xs (fun i => a i * p i) = q^(n*n)*(accum xs (fun i => a i * x^i) + q*e) := by
    intro xs
    induction xs with
    | nil => exact fun _ => ⟨0,by simp⟩
    | cons i xs ih =>
      intro mem
      obtain ⟨e,he⟩ := ih fun j hj => mem j (List.mem_cons_of_mem _ hj)
      obtain ⟨v,hv⟩ := sample_monomial q x hq i (mem i (by simp))
      change p i = _ at hv
      refine ⟨a i*v+e, ?_⟩
      rw [accum_cons,accum_cons,hv,he]
      grind
  obtain ⟨e,he⟩ := h u (by intro i hi; simp [u] at hi; omega)
  refine ⟨e,Eq.trans ?_ he⟩
  simp only [curve,eval,id_eq,← accum_mul]
  rw [accum_swap (List.range (n+1)) u (fun j i => a i * (q^j)^i * sample n j q x)]
  simp only [p,← mul_accum,Int.mul_assoc]

end MSSC.Pack
