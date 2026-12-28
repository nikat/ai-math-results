import SerialTag32.LiveTick

/-! The number of background clock ticks between mask applications
has no effect on the maximum storage. -/
namespace SerialTag32.Live
open Space Packet

theorem travel (k : Nat) (code : Plan) (j i n : Nat) (small : i+n ≤ width)
    (gap : i+n ≤ center ∨ center < i) {bs : Banks} (hv : Valid bs) {x : Nat} (cap : dataSize bs ≤ x) :
    Through (budget k x) (atBit k code j i bs false).raw
      (atBit k code j (i+n) bs false).raw := by
  induction n with
  | zero => exact ⟨0, Segment.zero _ _⟩
  | succ n ih =>
    obtain ⟨m, pre⟩ := ih (by omega) (by omega)
    have h := background k code j (i+n) (by omega) (by omega) hv false (.inl rfl)
    obtain ⟨r, _, post⟩ := tick k code j (i+n) hv false h cap
    exact ⟨m+r, pre.trans post⟩

theorem reach_test (k : Nat) (code : Plan) (j : Nat)
    {bs : Banks} (hv : Valid bs) {x : Nat} (cap : dataSize bs ≤ x) :
    let c := row k code j
    Forward (budget k x) (boundary k code j bs)
      (atBit k code j (center+1) (execute c bs) (parityOf c bs)).raw := by
  obtain ⟨n, pre⟩ := travel k code j 0 center (by decide) (.inl (by decide)) hv cap
  rw [Nat.zero_add] at pre
  obtain ⟨m, hm, post⟩ := tick k code j center hv false (command k code j hv) cap
  exact ⟨n+m, by omega, pre.trans post⟩

theorem after_gap (k : Nat) (code : Plan) (j i : Nat) (hi : center < i) (le : i ≤ width)
    {bs : Banks} (fit : Valid bs) {x : Nat} (cap : dataSize bs ≤ x) :
    Through (budget k x) (atBit k code j i bs false).raw (boundary k code (j+1) bs) := by
  obtain ⟨n, pre⟩ := travel k code j i (width-i) (by omega) (.inr hi) fit cap
  rw [Nat.add_sub_of_le le] at pre
  have wrap : atBit k code j width bs false =
      atBit k code (j+1) 0 bs false := by
    unfold atBit
    rw [Nat.mul_succ, Nat.add_zero]
  rw [wrap] at pre
  exact ⟨n,pre⟩

theorem continue_packet (k : Nat) (code : Plan) (j : Nat)
    {bs : Banks} (hv : Valid bs) (hgo : reports (row k code j) bs = false)
    {x : Nat} (cap : dataSize bs ≤ x) (cap' : dataSize (execute (row k code j) bs) ≤ x) :
    Forward (budget k x) (boundary k code j bs)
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
  have start := (reach_test k code j hv cap).trans (tick k code j _ fit _ h cap')
  obtain ⟨n, pre⟩ := after_gap k code j (center+1+1) (by decide) (by decide) fit cap'
  obtain ⟨m, hm, pos⟩ := start
  exact ⟨m+n, Nat.add_pos_left hm n, pos.trans pre⟩

theorem stop_packet (k : Nat) (code : Plan) (j : Nat)
    {bs : Banks} (hv : Valid bs) (he : reports (row k code j) bs = true)
    {x : Nat} (cap : dataSize bs ≤ x) (cap' : dataSize (execute (row k code j) bs) ≤ x) :
    Forever (budget k x) (boundary k code j bs) := by
  obtain ⟨ht,hq⟩ := Bool.and_eq_true _ _ |>.mp he
  have low : wave k code (width*j+(center+1)) = false := by
    rw [at_time k code j _ (by decide), next_bit, ht]; rfl
  have h := reach_test k code j hv cap
  dsimp only at h
  rw [hq] at h
  obtain ⟨e,_⟩ := station_stop (periodic k code) low (execute (row k code j) bs)
  obtain ⟨_,_,r⟩ := h
  exact r.endAt (stop k code j (center+1) (valid_apply hv _ _ _) true e cap')

theorem apply_size (bs : Banks) (m : Mask) (p q : Bool) :
    dataSize (applyMask m p q bs) ≤ 2*dataSize bs := by
  induction bs generalizing p with
  | nil => simp [applyMask,dataSize]
  | cons a bs ih =>
    obtain ⟨d,v⟩ := a
    have z : (replaceBank (m d) p q v).length ≤ 2*v.length := by
      have len (p : Bool) (w : Bits) : (prefixes p w).length=w.length := by
        induction w generalizing p <;> simp [prefixes, *]
      have h := List.length_filter_le id v
      unfold replaceBank
      split
      · simp [toggled,len];omega
      split
      · split
        · rw [Paired.dupLen];omega
        · unfold ones;omega
      · simp [toggled];omega
    specialize ih (if m d then foldX p v else p)
    rw [applyMask,dataSize,dataSize];omega

end SerialTag32.Live
