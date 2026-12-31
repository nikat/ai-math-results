import HeapBounds.PackGroup

/-! Savings from the already known comparisons on every cut of a heap. -/

namespace HeapBounds.Repack
open HeapBounds.Tree

variable {N n h p : ℕ} {s : Tree}

theorem capStock {k q : ℕ} {z : Ranks N → ℕ}
    (plan : Can (fun σ => z σ + q*(h * sortFee p)) (fun σ a =>
      Packed σ (q * count p * (n+1)) (q * count p)
        (q * reserve p h) (↑(List.range (q*count p*n))) a))
    (f : Multiset Tree) (l : Multiset ℕ) (w : width f + q*count p*(n+1) = 2^k)
    (d : l.card + 1 = f.card + q*count p)
    (e : labels f + l + ↑(List.range (q*count p*n)) = (List.range N : Multiset ℕ)) :
    ∃ P : Prog, ∀ σ : Ranks N, Ready f (value σ) →
        Delivers k (List.range N) P (value σ) (z σ + q * perGroup p h + allowance f) := by
  let A (a : Stock) (σ : Ranks N) :=
      Packed σ (q * count p * (n+1)) (q * count p)
        (q * reserve p h) (↑(List.range (q*count p*n))) a
  have next (a : Stock) : ∃ P : Prog, ∀ σ, A a σ → Ready f (value σ) →
      Delivers k (List.range N) P (value σ) (q * reserve p h + allowance f) := by
    by_cases h : ∃ σ, A a σ
    · obtain ⟨σ,b⟩ := h
      have sp : width (f+a.1) = 2^k := by rw [width_add,b.span,w]
      have eq : (l+a.2).card+1 = (f+a.1).card := by
        rw [Multiset.card_add,Multiset.card_add,b.gap]; omega
      obtain ⟨u,hu⟩ := regroup k (List.range N) _ _ sp eq
      refine ⟨u,fun σ g hf => ?_⟩
      obtain ⟨pt,hp,pe,us,ch⟩ := hu _ (hf.add g.ready) (by
        rw [labels_add,← e,← g.used]
        ac_rfl)
      rw [allowance_add] at ch
      exact ⟨pt,hp,pe,us,by have := g.cost; omega⟩
    · exact ⟨.pure nil,fun σ hp => (h ⟨σ,hp⟩).elim⟩
  choose r hr using next
  obtain ⟨u,hu⟩ := plan r
  refine ⟨u,fun σ hf => ?_⟩
  obtain ⟨a,b,run,cost,uses⟩ := hu σ
  obtain ⟨pt,hp,pe,us,ch⟩ := hr a σ b hf
  unfold Delivers
  rw [run,perGroup,Nat.mul_add]
  exact ⟨pt,hp,pe,uses us,by dsimp at cost; omega⟩

theorem grouped_perfect {g : Prog} (hs : Complete h s) (fs : Fits n s)
    (len : s.keys.length = n) (gp : Good n s g) (k p q r : ℕ)
    (e : q*count p*(n+1)+r = 2^k) :
    optCost (2^k-1) + 2*((k:ℝ)+1) ≤ q * ((count p : ℝ)*mean n g + perGroup p h) + 2*r := by
  have mn : q * count p * n ≤ 2^k-1 := by
    rw [Nat.mul_add,Nat.mul_one] at e
    by_cases zero : q * count p = 0
    · simp [zero]
    · omega
  obtain ⟨z,ez,hz⟩ := prepare hs fs len gp q p mn
  have x := finishRepeated n k (q*count p) r (q*perGroup p h) e z (capStock hz)
  rw [ez,Nat.cast_mul] at x
  linarith only [x]

/-- Amortize the root budget over arbitrarily many groups at perfect sizes. -/
theorem batch_lower {g : Prog} (hs : Complete h s) (fs : Fits n s)
    (len : s.keys.length = n) (gp : Good n s g) (p : ℕ) :
    sInf {c : ℝ | Achievable c} * (n+1) ≤ mean n g + perGroup p h / (count p : ℝ) := by
  have pos : 0 < count p := by unfold count; positivity
  have pos' : 0 < (count p : ℝ) := by exact_mod_cast pos
  let M := count p * (n+1)
  let c := (count p : ℝ) * mean n g + perGroup p h
  have cp : 0 ≤ c := by unfold c mean; positivity
  suffices h : sInf {c : ℝ | Achievable c} * M ≤ c by
    unfold M c at h
    push_cast at h
    apply (mul_le_mul_iff_of_pos_right pos').mp
    rw [add_mul,div_mul_cancel₀ _ pos'.ne']
    linarith only [h]
  by_contra! bad
  obtain ⟨k,_,big⟩ := absorb_at_height (2*(M:ℝ)^2) (sub_pos.mpr bad) 0
  let q := 2^k/M
  let r := 2^k%M
  have e : q*M+r = 2^k := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have a : (q:ℝ)*M ≤ (2:ℝ)^k := by exact_mod_cast (show q*M ≤ 2^k by omega)
  have b : (r:ℝ) ≤ M := by
    exact_mod_cast (Nat.mod_lt (2^k) (show 0 < M by unfold M; positivity)).le
  have bound : sInf {c : ℝ | Achievable c} * (2:ℝ)^k ≤ q*c + 2*r :=
    (optCost_perfect_lower k).trans
      (grouped_perfect hs fs len gp k p q r (by rw [Nat.mul_assoc]; exact e))
  have step := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) M)
  have rem := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) M)
  linarith only [big,step,rem,mul_le_mul_of_nonneg_right a cp,Nat.cast_nonneg (α:=ℝ) k]

end HeapBounds.Repack
