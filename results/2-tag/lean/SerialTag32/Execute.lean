import SerialTag32.Packet

/-! Reduction of the ordinary tag system to one cyclic list of commands.
Every compiled instruction, including its setup and trailing idle time, is
a positive quiet trajectory up to the next packet or the report. -/
namespace SerialTag32
namespace Packet
open Signal

def atBit (k : Nat) (code : Plan) (j i : Nat) (bs : Banks) (h : Bool) :=
  station (23+k) (wave k code) (width*j+i) bs h

def boundary (k : Nat) (code : Plan) (j : Nat) (bs : Banks) : Word :=
  (atBit k code j 0 bs false).raw

theorem fitsClock (k : Nat) {bs : Banks} (h : Valid bs) :
    Fits (2^(23+k)) bs := by
  apply more h.1
  rw [Nat.pow_add, show 2^23 = 8388608 by decide]
  have := Nat.two_pow_pos k
  omega

theorem background (k : Nat) (code : Plan) (j i : Nat)
    (small : i < width) (other : i ≠ center)
    {bs : Banks} (hv : Valid bs) (h : Bool)
    (safe : h = false ∨ bit (row k code j) i = true) :
    (atBit k code j i bs h).tick = some (atBit k code j (i+1) bs false) := by
  have eq := at_time k code j i small
  unfold atBit
  rw [← Nat.add_assoc]
  cases a : bit (row k code j) i with
  | false =>
    have hh : h = false := safe.resolve_right (by simp [a])
    subst h
    exact station_idle (periodic k code) (eq.trans a) bs
  | true =>
    apply station_reset (periodic k code) (eq.trans a) (fitsClock k hv)
    intro d v mem
    have hd := hv.2 d v mem
    obtain ⟨le,off⟩ := isolated _ i other a d hd
    refine ⟨power hd, by omega, ?_⟩
    rw [Nat.add_sub_assoc le, at_time k code j _ (by omega)]
    exact off

theorem travel (k : Nat) (code : Plan) (j i n : Nat) (small : i+n ≤ width)
    (gap : i+n ≤ center ∨ center < i) {bs : Banks} (hv : Valid bs) :
    ∃ m, Quiet m (atBit k code j i bs false).raw
      (atBit k code j (i+n) bs false).raw := by
  induction n with
  | zero => exact ⟨0, Quiet.zero _⟩
  | succ n ih =>
    obtain ⟨m, pre⟩ := ih (by omega) (by omega)
    have h := background k code j (i+n) (by omega) (by omega) hv false (.inl rfl)
    obtain ⟨r, _, post⟩ := State.tick_some h
    exact ⟨m+r, pre.trans post⟩

def parityOf (c : Cmd) (bs : Banks) := selectedEnd c.mask false bs
def execute (c : Cmd) (bs : Banks) := applyMask c.mask false (parityOf c bs) bs
def reports (c : Cmd) (bs : Banks) := c.test && parityOf c bs

theorem command (k : Nat) (code : Plan) (j : Nat)
    {bs : Banks} (hv : Valid bs) :
    let c := row k code j
    (atBit k code j center bs false).tick =
      some (atBit k code j (center+1) (execute c bs) (parityOf c bs)) := by
  dsimp only [atBit]
  rw [← Nat.add_assoc]
  have ha := (at_time k code j center (by decide)).trans (center_high _)
  apply station_fire (periodic k code) ha (fitsClock k hv) (m := (row k code j).mask)
  intro d v mem
  have hd := hv.2 d v mem
  have b := bounds d hd
  have le : d ≤ center := by unfold center; omega
  refine ⟨power hd, by omega, ?_⟩
  rw [Nat.add_sub_assoc le, at_time k code j _ (by unfold center width; omega)]
  exact addressed _ d hd

theorem reach_test (k : Nat) (code : Plan) (j : Nat)
    {bs : Banks} (hv : Valid bs) :
    let c := row k code j
    Progress (boundary k code j bs)
      (atBit k code j (center+1) (execute c bs) (parityOf c bs)).raw := by
  obtain ⟨n, pre⟩ := travel k code j 0 center (by decide) (.inl (by decide)) hv
  rw [Nat.zero_add] at pre
  obtain ⟨m, hm, post⟩ := State.tick_some (command k code j hv)
  exact ⟨n+m, by omega, pre.trans post⟩

theorem after_gap (k : Nat) (code : Plan) (j i : Nat) (hi : center < i) (le : i ≤ width)
    {bs : Banks} (fit : Valid bs) :
    ∃ n, Quiet n (atBit k code j i bs false).raw (boundary k code (j+1) bs) := by
  obtain ⟨n, pre⟩ := travel k code j i (width-i) (by omega) (.inr hi) fit
  rw [Nat.add_sub_of_le le] at pre
  have wrap : atBit k code j width bs false =
      atBit k code (j+1) 0 bs false := by
    unfold atBit
    rw [Nat.mul_succ, Nat.add_zero]
  rw [wrap] at pre
  exact ⟨n,pre⟩

theorem continue_packet (k : Nat) (code : Plan) (j : Nat)
    {bs : Banks} (hv : Valid bs) (hgo : reports (row k code j) bs = false) :
    Progress (boundary k code j bs)
      (boundary k code (j+1) (execute (row k code j) bs)) := by
  let c := row k code j
  have fit : Valid (execute c bs) := valid_apply hv _ _ _
  have safe : parityOf c bs = false ∨ bit c (center+1) = true := by
    rw [next_bit]
    change (c.test && parityOf c bs) = false at hgo
    cases eq : c.test
    · exact Or.inr rfl
    · rw [eq, Bool.true_and] at hgo
      exact Or.inl hgo
  have h := background k code j (center+1) (by decide) (by decide)
    fit (parityOf c bs) safe
  have start := (reach_test k code j hv).trans (State.tick_some h)
  obtain ⟨n, pre⟩ := after_gap k code j (center+1+1) (by decide) (by decide) fit
  obtain ⟨m, hm, pos⟩ := start
  exact ⟨m+n, Nat.add_pos_left hm n, pos.trans pre⟩

def observation (k : Nat) (code : Plan) (j : Nat) (bs : Banks) :=
  (mount (wave k code) (width*j+(center+1)+1) (2^(23+k)) bs).cells

theorem stop_packet (k : Nat) (code : Plan) (j : Nat)
    {bs : Banks} (hv : Valid bs) (he : reports (row k code j) bs = true) :
    ∃ xs, Progress (boundary k code j bs) (frame xs) ∧
      unmark xs = observation k code j (execute (row k code j) bs) := by
  obtain ⟨ht,hq⟩ := Bool.and_eq_true _ _ |>.mp he
  have low : wave k code (width*j+(center+1)) = false := by
    rw [at_time k code j _ (by decide), next_bit, ht]; rfl
  have h := reach_test k code j hv
  dsimp only at h
  rw [hq] at h
  obtain ⟨e,obs⟩ := station_stop (periodic k code) low (execute (row k code j) bs)
  obtain ⟨xs, j', data⟩ := State.tick_none e
  exact ⟨xs, h.trans j', data.trans obs⟩

end Packet
end SerialTag32
