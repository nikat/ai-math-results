import ClockSpectra.TraceUniformUpper
namespace ClockSpectra.Trace.Four
variable {P : Rules} {w : Word}

def size (w : Word) := w.count 0 + 2*w.count 1

theorem Uniform.identity (h : Uniform P) (hb : Balanced P w)
    (he : score P w = 3*w.length) : Good P w := by
  have all (u : Word) (hu : Balanced P u) (hf : score P u = 3*u.length)
      (xs : List Bool) : (run P (u.flatMap P) xs).length ≤ 2*((A P+B P)*size u) ∧
      ClockSpectra.parity (run P (u.flatMap P) xs) = false := by
    induction xs generalizing u with
    | nil =>
      have hg := h.equation hu false
      have hk : score P (subword P u false) ≤ (A P+B P)*size u := by
        unfold score size
        rw [Nat.add_mul,h.upper]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul_left _ (by have := hu false; omega))
      have hlen : (u.flatMap P).length = degree P u := (expansions h.toPattern u).2.2
      simp [ClockSpectra.parity,run,-List.length_flatMap,hlen]
      omega
    | cons x xs ih =>
      have hg := h.equation hu x
      have hs : size (subword P u x) = size u := by
        unfold size
        rw [h.upper,hu x,Nat.add_comm]
      have hl : (u.flatMap P).length = degree P u := (expansions h.toPattern u).2.2
      have ht := stripe_lengths (u.flatMap P)
      have hn : score P (subword P u x) = 3*(subword P u x).length := by
        change _ = 3*(stripe x (u.flatMap P)).length
        cases x <;> omega
      have hh := ih _ (h.bal u x) hn
      rw [hs] at hh
      rw [run,sweep_stripe]
      exact hh
  exact ⟨⟨_,fun xs => (all _ hb he xs).1⟩,fun xs => (all _ hb he xs).2⟩

theorem Uniform.pad (h : Uniform P) (hb : Balanced P w) {n : Nat}
    (hl : w.length ≤ n) (he : score P w = 3*n) : TokenLength P zero n := by
  let v : Word := List.replicate (n-w.length) 2
  have ha : v.count 0 = 0 := by simp [v,List.count_replicate]
  have hc : v.count 1 = 0 := by simp [v,List.count_replicate]
  have ht : (w++v).length = n := by simp [v]; omega
  refine ⟨w++v,ht,h.identity ?_ ?_⟩
  · intro x
    have he := Binary.count_stripe 1 (v.flatMap P)
    rw [(expansions h.toPattern v).2.1,ha] at he
    unfold subword
    rw [List.flatMap_append,stripe_append,List.count_append,List.count_append,ha]
    have hh := hb x
    unfold subword at hh
    cases (x ^^ ClockSpectra.parity (w.flatMap P)) <;> omega
  · unfold score at *
    rw [ht,List.count_append,List.count_append,ha,hc,Nat.add_zero,Nat.add_zero]
    exact he

end ClockSpectra.Trace.Four
