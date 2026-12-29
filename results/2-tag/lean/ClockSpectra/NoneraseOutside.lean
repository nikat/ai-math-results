import ClockSpectra.NoneraseOdd

/-! The two outside orders of the odd sink pair. The signed count on
token words is halved and negated by both sections of an even word. -/
namespace ClockSpectra.Outside
open Profile
abbrev W := List Letter
def wt (w : W) : Int := w.count 1 - (w.count 2 : Int)
def delta (w : W) := wt (stripe false w) - wt (stripe true w)

structure Shape (P : Rules) : Prop where
  one : P 1 = [1,2,2] ∨ P 1 = [2,2,1]
  two : P 2 = [1]
  closed : 0 ∉ P 0
  even : parity (P 0) = false

variable {P : Rules} {w u : W}

theorem st (x : Bool) (w v : W) : stripe x (w ++ v) =
    stripe x w ++ stripe (x ^^ parity w) v := by
  induction w generalizing x with
  | nil => simp [stripe]
  | cons i w ih => cases x <;> simp [stripe,ih]

theorem wt_append (u v : W) : wt (u ++ v) = wt u + wt v := by
  simp [wt]; omega

theorem Shape.core (h : Shape P) : OddPair.Core P where
  closed i := by
    rcases (show i=0 ∨ i=1 ∨ i=2 from (by decide : ∀ j : Letter, j=0 ∨ j=1 ∨ j=2) i) with rfl|rfl|rfl
    · exact h.closed
    · rcases h.one with e|e <;> simp [e]
    · simp [h.two]
  even := h.even
  odd i hi := by
    rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i hi with rfl|rfl
    · rcases h.one with e|e <;> simp [e]
    · simp [h.two]



theorem Shape.rule {w : W} (h : Shape P) (hw : 0 ∉ w) (hp : parity w = false) (x : Bool) :
    2 * wt (stripe x (w.flatMap P)) = -wt w ∧
    2 * (stripe x (w.flatMap P)).length = 2*w.length + (wt w : Int) := by
  match w with
  | [] => simp [wt,stripe]
  | [i] => simp at hp
  | i :: j :: v =>
    simp only [List.mem_cons,not_or] at hw
    simp only [parity_cons,Bool.not_not] at hp
    obtain ⟨hl,hr⟩ := Shape.rule h hw.2.2 hp x
    have hi : i=1 ∨ i=2 := (by decide : ∀ a : Letter, 0 ≠ a → a=1 ∨ a=2) _ hw.1
    have hj : j=1 ∨ j=2 := (by decide : ∀ a : Letter, 0 ≠ a → a=1 ∨ a=2) _ hw.2.1
    have hpair : parity (P i ++ P j) = false :=
      by rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases h.one with ha|ha <;>
           simp [ha,h.two]
    rw [List.flatMap_cons,List.flatMap_cons,← List.append_assoc,st,hpair,Bool.xor_false,
        wt_append,List.length_append]
    have he : 2 * wt (stripe x (P i ++ P j)) = -wt [i,j] ∧
        2 * (stripe x (P i ++ P j)).length = 4 + (wt [i,j] : Int) := by
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> cases x <;>
        rcases h.one with ha|ha <;> simp only [ha,h.two] <;> decide
    rw [show i :: j :: v = [i,j] ++ v from rfl,wt_append,List.length_append]
    simp only [List.length_cons,List.length_nil]
    omega


theorem counts (hw : 0 ∉ w) : w.length = w.count 1 + w.count 2 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at hw
    rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i hw.1 with rfl|rfl <;>
      simp [ih hw.2] <;> omega

theorem Shape.identity (h : Shape P) (hw : 0 ∉ w) (hz : wt w = 0) :
    Realizes P (w.flatMap P) zero := by
  have aux (w : W) (hw : 0 ∉ w) (hz : wt w = 0) (xs) :
      (run P (w.flatMap P) xs).length ≤ 3*w.length ∧
      parity (run P (w.flatMap P) xs) = false := by
    induction xs generalizing w with
    | nil =>
      have small (u : W) (hu : 0 ∉ u) : (u.flatMap P).length ≤ 3*u.length := by
        induction u with
        | nil => simp
        | cons i u ih =>
          simp only [List.mem_cons,not_or] at hu
          have ha := ih hu.2
          have hi : (P i).length ≤ 3 := by
            rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i hu.1 with rfl|rfl
            · rcases h.one with e|e <;> simp [e]
            · simp [h.two]
          rw [List.flatMap_cons,List.length_append,List.length_cons]; omega
      rw [run,h.core.eq hw]
      exact ⟨small _ hw,by have := counts hw; unfold wt at hz; simp [parity]; omega⟩
    | cons x xs ih =>
      have hp : parity w = false := by
        have := counts hw; unfold wt at hz; simp [parity]; omega
      obtain ⟨hh,hl⟩ := h.rule hw hp x
      rw [run,sweep_stripe]
      have hv : 0 ∉ stripe x (w.flatMap P) := fun hin => h.core.noC _ (Terminal.stripe_sub _ _ _ hin)
      rw [show w.length = (stripe x (w.flatMap P)).length by omega]
      exact ih _ hv (by omega)
  exact ⟨⟨_,fun xs => (aux _ hw hz xs).1⟩,fun xs => (aux _ hw hz xs).2⟩

theorem Shape.required (h : Shape P) (hw : 0 ∉ w) (ht : Realizes P (w.flatMap P) zero) :
    wt w = 0 := by
  generalize he : (wt w).natAbs = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases hz : wt w = 0
    · exact hz
    have hp : parity w = false := (h.core.eq hw).symm.trans (ht.2 [])
    have hh := (h.rule hw hp false).1
    have hs := realizes_step ht false
    rw [sweep_stripe] at hs
    have hv : 0 ∉ stripe false (w.flatMap P) := fun hin =>
      h.core.noC _ (Terminal.stripe_sub _ _ _ hin)
    have := ih _ (show (wt (stripe false (w.flatMap P))).natAbs < n by omega) hv hs rfl
    omega

theorem delta_app (w v : W) :
    delta (w ++ v) = delta w + (if parity w then -delta v else delta v) := by
  simp only [delta,st,wt_append]
  cases parity w <;> simp <;> omega

theorem Shape.imbalance (h : Shape P) (u : W) :
    ∃ k : Int, k % 2 = (u.count 0 : Int) % 2 ∧
      delta (u.flatMap P) = (parity (u.flatMap P)).toNat + k * delta (P 0) := by
  induction u with
  | nil => exact ⟨0,rfl,by simp [delta,stripe]⟩
  | cons i u ih =>
    obtain ⟨k,hk,he⟩ := ih
    rw [List.flatMap_cons,delta_app,parity_append,he,List.count_cons]
    by_cases hi : i = 0
    · rw [hi,h.even]
      refine ⟨k+1,?_,?_⟩
      · simp; omega
      · rw [Int.add_mul]; simp; omega
    · have h1 : delta (P i) = 1 := by
        rcases (by decide : ∀ j : Letter, 0 ≠ j → j=1 ∨ j=2) i (Ne.symm hi) with rfl|rfl
        · rcases h.one with e|e <;> rw [e] <;> decide
        · rw [h.two]; decide
      rw [h.core.odd i (Ne.symm hi),h1]
      refine ⟨-k,?_,?_⟩
      · simp [hi]; omega
      · rw [Int.neg_mul]
        cases parity (u.flatMap P) <;> simp <;> omega

theorem Shape.negative (h : Shape P) (hd : delta (P 0) ≠ 0) : HasClass P .I := by
  apply OddPair.no_odd
  intro u hu
  have hz (x) : wt (stripe x (u.flatMap P)) = 0 := by
    have hs := realizes_step hu x
    rw [sweep_stripe] at hs
    exact h.required (fun hin => h.core.noC _ (Terminal.stripe_sub _ _ _ hin)) hs
  obtain ⟨k,hk,he⟩ := h.imbalance u
  rw [show delta (u.flatMap P) = 0 by simp [delta,hz],
    show parity (u.flatMap P) = false from hu.2 []] at he
  simp at he
  have hm := h.core.count hu
  have h0 : k = 0 := (Int.mul_eq_zero.mp he.symm).resolve_right hd
  omega


theorem Shape.positive (h : Shape P) (hd : delta (P 0) = 0) : HasClass P .II := by
  have h4 : TokenLength P zero 4 :=
    ⟨[1,2,1,2],rfl,h.identity (by decide) (by decide)⟩
  have aux (k : Int) : ∃ v : W, 0 ∉ v ∧ parity v = false ∧ wt v = 2*k := by
    by_cases hk : 0 ≤ k
    · refine ⟨List.replicate (2*k.toNat) 1,by simp,by simp [parity],?_⟩
      simp [wt,List.count_replicate]; omega
    · refine ⟨List.replicate (2*(-k).toNat) 2,by simp,by simp [parity],?_⟩
      simp [wt,List.count_replicate]; omega
  obtain ⟨v,hv,hp,hk⟩ := aux (wt (stripe false (P 0)))
  refine h.core.success h4 (u := 0 :: v) ?_ ?_
  · rw [List.length_cons]; simp [parity] at hp; omega
  have hr : parity ((0 :: v).flatMap P) = false := by
    rw [List.flatMap_cons,parity_append,h.even,h.core.eq hv,hp]; rfl
  refine realizes_iff.mpr ⟨hr,fun x => ?_⟩
  rw [sweep_stripe]
  apply h.identity
  · exact fun hin => h.core.noC _ (Terminal.stripe_sub _ _ _ hin)
  · rw [List.flatMap_cons,st,h.even,Bool.xor_false,wt_append]
    have hx := (h.rule hv hp x).1
    have eq : wt (stripe x (P 0)) = wt (stripe false (P 0)) := by
      unfold delta at hd; cases x <;> omega
    omega

def classify (P : Rules) : Label := if delta (P 0) = 0 then .II else .I

theorem classify_correct (h : Shape P) : HasClass P (classify P) := by
  unfold classify
  split
  next hd => exact h.positive hd
  next hd => exact h.negative hd

end ClockSpectra.Outside
