import ClockSpectra.Signed
/-! Two coprime identity lengths and three-bit exclusions for AB,C,BAAB. -/
namespace ClockSpectra.Exceptional
open Pump Profile Window

def five : W := [2,1,0,1,0]
def rotations : List W :=
  [five,[1,0,1,0,2],[0,1,0,2,1],[1,0,2,1,0],[0,2,1,0,1]]

theorem rotation_id (w : W) (hw : w ∈ rotations) : Realizes T (w.flatMap T) zero := by
  let S : Pump.Graph := rotations.map (fun v => (v.flatMap T,false,nul))
  have hs : Pump.closed T S = true := by unfold S; decide +kernel
  rw [← zeroMask]
  exact witness hs (List.mem_map.mpr ⟨w,hw,rfl⟩)

theorem basic : Realizes T (five.flatMap T) zero := rotation_id _ (by decide)
theorem bounded (w : W) : Bounded T w := by
  refine bounded_letters.mpr (fun i _ => bounded_letters.mp basic.1 i ?_)
  exact (by decide : ∀ j : Fin 3, j ∈ five.flatMap T) i

theorem zero_of_feed {w : W} (h : ∀ p, feed T w p = p) : Realizes T w zero := by
  refine ⟨bounded _,?_⟩
  intro xs
  have aux (v : W) (xs : List Bool) (e : feed T v (xs++[false]) = xs++[false]) :
      parity (run T v xs) = false := by
    induction xs generalizing v with
    | nil => simpa [run] using (List.cons.inj e).1
    | cons x xs ih => exact ih _ (List.cons.inj e).2
  exact aux _ xs (h _)

theorem long {w : Word} (h : check 3 w = true) :
    TokenLength T zero (w.flatMap pos).length :=
  ⟨w.flatMap pos,rfl,zero_of_feed (correct h)⟩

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

/-- A pair of inputs with distinct first bits has an invariant on three levels. -/
def color : List Bool → List Bool → Bool
  | [x,y,z], [_,v,w] => x ^^ (y && v) ^^ z ^^ w
  | _,_ => false

theorem local_color : ∀ (i : Fin 3) (x y v z w : Bool),
    color (feed T (T i) [x,y,z]) (feed T (T i) [!x,v,w]) =
      color [x,y,z] [!x,v,w] := by decide +kernel

theorem fixed_color (u : W) (x y v z w : Bool) :
    color (feed T (u.flatMap T) [x,y,z]) (feed T (u.flatMap T) [!x,v,w]) =
      color [x,y,z] [!x,v,w] := by
  induction u generalizing x y v z w with
  | nil => rw [List.flatMap_nil,Lift.feed_zero (realizes_nil T),Lift.feed_zero (realizes_nil T)]
  | cons i u ih =>
    rw [List.flatMap_cons,feed_join,feed_join,← local_color i x y v z w]
    simp only [feed,Bool.not_xor]
    exact ih _ _ _ _ _

theorem no_first {u : W} {m} (h : Realizes T (u.flatMap T) m) : m 0 = false := by
  have act (x y : Bool) : feed T (u.flatMap T) [x,y,false] =
      [x ^^ m 0, y ^^ m 1, false ^^ m 2] := by
    rw [feed,feed,feed,feed]
    rw [show parity (u.flatMap T) = m 0 from h.2 [],
      show parity (sweep T x (u.flatMap T)) = m 1 from h.2 [x],
      show parity (sweep T y (sweep T x (u.flatMap T))) = m 2 from h.2 [x,y]]
  have hc := fixed_color u false false true false false
  rw [act,act] at hc
  cases h1 : m 1 <;> cases h2 : m 2 <;> simpa [h1,h2,color] using hc

theorem of_pulse (h : spectrum T pulse) : HasClass T .II := by
  intro m
  constructor
  · intro hm n
    induction n generalizing m with
    | zero =>
      obtain ⟨u,hu⟩ := hm
      have hs := realizes_step hu false
      rw [sweep_stripe] at hs
      exact no_first hs
    | succ n ih => exact ih _ (spectrum_shift hm)
  · intro hm
    have he : m = prepend (m 0) zero := by
      funext n
      cases n with
      | zero => rfl
      | succ n => exact hm n
    rw [he]
    cases m 0
    · have hz : prepend false zero = zero := by funext n; cases n <;> rfl
      rw [hz]
      exact spectrum_zero T
    · exact h

theorem classified {w : Word} (h : check 3 w = true) (hs : (w.flatMap pos).length = 34304) :
    HasClass T .II := of_pulse (lower h hs)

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
