import ClockSpectra.Extra

/-!
# Physical boundedness of critical sources

For a nonzero central gap repeated passage to the doubled core reaches
an odd gap. The last core is bounded by rigidity. Each previous word
is its suffix, so boundedness propagates back to the original word.
-/
namespace ClockSpectra.PeriodSource
open Profile Same Opposite ClockSpectra.Singleton Extra

variable {P : Rules} {i j : Letter} {q : Nat}

theorem bounded_twin {w : W} {b : Shape} (h : Base P i j 2 1)
    (hw : Twin P 2 w b) (hd : b.d (parity w) ≠ 0) : Bounded P w := by
  suffices ∀ t, (b.d (parity w)).natAbs ≤ t → Bounded P w from this _ (Nat.le_refl _)
  intro t
  induction t generalizing b w with
  | zero => intro; omega
  | succ t ih =>
    intro ht
    suffices hc : Bounded P (core P 2 w b.m) from (bounded_append.mp hc).2
    cases he : digit (b.d (parity w)) with
    | true => exact (hw.last h he).bounded h
    | false =>
      have hpar : parity (core P 2 w b.m) = parity w := by
        rw [h.core_parity]
        rw [b.gap_parity] at he
        exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ he
      have hy := next_d _ _ he
      exact ih (hw.next h he) (by rw [hpar]; omega) (by rw [hpar]; omega)

theorem bounded_unsplit (h : Base P i j 2 1) (hc : (P i).count i = 2)
    (hp : 2 < (P i).length) (hd : diverges P i j = false)
    (hs : (stripe true (P i)).count i ≠ 1) : Bounded P (P i) := by
  let a := stripe true (P i)
  let b := stripe false (P i)
  have sa : sweep P (true ^^ false) (P i) = Singleton.unpack P i 2 (bins i j 1 a) := by
    rw [h.unpack]; exact sweep_stripe ..
  have sb : sweep P (true ^^ true) (P i) = Singleton.unpack P i 2 (bins i j 1 b) := by
    rw [h.unpack]; exact sweep_stripe ..
  have cnt : a.count i + b.count i = 2 := (stripes_count i (P i)).trans hc
  have len₀ := bins_len i j 1 a
  have len₁ := bins_len i j 1 b
  have low₀ := (bins_size i j a h.pos).2 rfl
  have low₁ := (bins_size i j b h.pos).2 rfl
  have pos₀ : 0 < a.length := by unfold a; have := stripe_lengths (P i); omega
  have pos₁ : 0 < b.length := by unfold b; have := stripe_lengths (P i); omega
  have one (u : List Nat) (hu : u.length = 1) : ∃ v, u = [v] := by
    match u with
    | [v] => exact ⟨v,rfl⟩
    | [] | _::_::_ => simp at hu
  have three (u : List Nat) (hu : u.length = 3) : ∃ l m r, u = [l,m,r] := by
    match u with
    | [l,m,r] => exact ⟨l,m,r,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hu
  change a.count i ≠ 1 at hs
  unfold diverges at hd
  rcases (show a.count i = 2 ∨ b.count i = 2 by omega) with ha|hb
  · obtain ⟨l,m,u,hl⟩ := three (bins i j 1 a) (by omega)
    obtain ⟨v,hv⟩ := one (bins i j 1 b) (by omega)
    rw [hl] at sa
    rw [hv] at sb low₁
    simp at low₁
    have tw : Twin P 2 (P i) ⟨false,l,m,u,v⟩ := by
      intro x
      cases x
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sa
      · exact sb
    apply bounded_twin h tw
    simp [a,b] at hl hv
    rw [hl,hv] at hd
    simpa [show 0 < v by omega] using hd
  · obtain ⟨v,hv⟩ := one (bins i j 1 a) (by omega)
    obtain ⟨l,m,u,hl⟩ := three (bins i j 1 b) (by omega)
    rw [hv] at sa low₀
    rw [hl] at sb
    simp at low₀
    have tw : Twin P 2 (P i) ⟨true,l,m,u,v⟩ := by
      intro x
      cases x
      · exact sa
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sb
    apply bounded_twin h tw
    simp [a,b] at hl hv
    rw [hv,hl] at hd
    simpa [show 0 < v by omega] using hd

theorem bounded_source (h : Source P i j q) (hd : diverges P i j = false) :
    Bounded P (P i) := by
  by_cases hs : (stripe true (P i)).count i = 1
  · exact (h.shift hs).bounded
  have he : clone P j i = P i := by simp [clone,h.ne]
  have hh : diverges (clone P j) i j = false := by simpa [diverges,he] using hd
  have hb := bounded_unsplit h.base (by rw [he,h.two])
    (by rw [he,h.len]; exact Nat.succ_lt_succ h.large) hh (by rw [he]; exact hs)
  rw [he] at hb
  obtain ⟨K,hK⟩ := hb
  exact ⟨K,fun xs => by rw [←h.same h.closed]; exact hK xs⟩

end ClockSpectra.PeriodSource

