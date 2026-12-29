import ClockSpectra.Signed
/-! Two coprime identity lengths and three-bit exclusions for AB,C,BAAB. -/
namespace ClockSpectra.Exceptional
open Pump Profile Window

def five : W := [2,1,0,1,0]
theorem basic : Realizes T (five.flatMap T) zero := rel (by decide +kernel)
theorem bounded (w : W) : Bounded T w := by
  refine bounded_letters.mpr (fun i _ => bounded_letters.mp basic.1 i ?_)
  exact (by decide : ∀ j : Fin 3, j ∈ five.flatMap T) i

theorem long {w : Word} (h : check 3 w = true) :
    TokenLength T zero (w.flatMap pos).length := by
  refine ⟨w.flatMap pos,rfl,bounded _,?_⟩
  have aux (v : W) (xs : List Bool) (e : feed T v (xs++[false]) = xs++[false]) :
      parity (run T v xs) = false := by
    induction xs generalizing v with
    | nil => simpa [run] using (List.cons.inj e).1
    | cons x xs ih => exact ih _ (List.cons.inj e).2
  exact fun xs => aux _ xs (correct h _)

theorem lower {w : Word} (h : check 3 w = true) (hs : (w.flatMap pos).length = 34304) :
    spectrum T pulse := by
  have hn := long h
  rw [hs] at hn
  have h5 : TokenLength T zero 5 := ⟨five,rfl,basic⟩
  have hg : LengthGcd (TokenLength T zero) 1 := by
    refine ⟨fun _ _ => Nat.one_dvd _,fun k hd => ?_⟩
    exact Nat.dvd_gcd (hd _ h5) (hd _ hn)
  obtain ⟨_,hm,he⟩ := (nonzero_iff_gcd_one T).mpr hg
  exact spectrum_pulse hm he

def orbit : Orbit := ⟨3,[0, 13, 21, 24, 35, 46, 55, 58, 66, 79, 86, 91, 97, 108, 116, 121]⟩

theorem classified {w : Word} (h : check 3 w = true) (hs : (w.flatMap pos).length = 34304) :
    HasClass T .II := by
  have lo : Window.read (probe .II) = pulse := by
    funext n
    match n with
    | 0 | 1 | 2 => rfl
    | n+3 => simp [Window.read,probe,nul,pulse,prepend,zero]
  refine pin (by decide) (lo.symm ▸ lower h hs) (fun t ht => group_sound (G := orbit)
    (by decide +kernel) ?_)
  simp [probes] at ht
  rcases ht with rfl|rfl <;> decide +kernel

theorem reverse_realizes {P : Rules} {w : W} {m} (h : Realizes P w m) :
    Realizes (back P) w.reverse m := by
  obtain ⟨⟨N,hN⟩,hp⟩ := h
  have both (xs : List Bool) : (run (back P) w.reverse xs).length ≤ N ∧
      parity (run (back P) w.reverse xs) = m xs.length := by
    have aux (v : W) (ys : List Bool) : ∃ zs, zs.length = ys.length ∧
        run (back P) v.reverse ys = (run P v zs).reverse := by
      induction ys generalizing v with
      | nil => exact ⟨[],rfl,rfl⟩
      | cons x ys ih =>
        let y := x ^^ (!parity v)
        obtain ⟨zs,hz,he⟩ := ih (sweep P y v)
        have e := reverse_step P v y
        rw [show (y ^^ (!parity v)) = x by simp [y]] at e
        exact ⟨y::zs,by simp [hz],by rw [run,e,run,he]⟩
    obtain ⟨zs,hz,he⟩ := aux w xs
    rw [he,List.length_reverse,show parity (run P w zs).reverse = parity (run P w zs)
      by simp [parity],hp,hz]
    exact ⟨hN _,rfl⟩
  exact ⟨⟨N,fun xs => (both xs).1⟩,fun xs => (both xs).2⟩

theorem reverse_class {P : Rules} {c : Label} (h : HasClass P c) : HasClass (back P) c := by
  intro m
  rw [←h m]
  constructor
  · rintro ⟨u,hu⟩
    have e : back (back P) = P := by funext i;simp [back]
    have a := reverse_realizes hu
    rw [e] at a
    exact ⟨_,a⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,reverse_realizes hu⟩

end ClockSpectra.Exceptional
