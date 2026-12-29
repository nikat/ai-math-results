import ClockSpectra.EqualLinkBase

/-! The normalized split pair. Length parity selects the counting proof
or the affine algorithm, whose copying letter is numbered zero. -/
namespace ClockSpectra.EqualLink
open Profile
variable {P : Rules}

def rename (P : Rules) : Rules := exchange P 0 2

theorem stripe_map (w : List Letter) (x : Bool) (g : Letter → Letter) :
    stripe x (w.map g) = (stripe x w).map g := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => cases x <;> simp [stripe,ih]

theorem renamed_stripe (w : List Letter) :
    EqualAffine.arity (stripe false (w.map (transpose 0 2))) = EqualSplit.separated w := by
  rw [stripe_map,EqualAffine.arity,EqualSplit.separated]
  have he (a) : ((stripe false w).map (transpose 0 2)).count a =
      (stripe false w).count (transpose 0 2 a) :=
    count_exchange (fun _ => stripe false w) 0 2 0 a
  rw [he,he,Nat.add_comm]
  rfl

theorem renamed_rows (h : EqualSplit.rows P=true) : EqualAffine.checkRows (rename P)=true := by
  obtain ⟨hc,aa,ab,ba,bb,hs,ht⟩ := of_decide_eq_true h
  apply affineRows
  · change (P 2).map (transpose 0 2)=[0]
    rw [hc];rfl
  · intro r c
    rw [EqualAffine.row,rename,count_exchange]
    cases r <;> cases c
    · exact bb
    · exact ba
    · exact ab
    · exact aa
  · intro r
    unfold EqualAffine.row rename exchange
    rw [renamed_stripe]
    cases r
    · exact ht
    · exact hs

theorem renamed_delta (h : (P 0).length%2 ≠ (P 1).length%2) :
    EqualAffine.delta (rename P)%2=1 := by
  rw [EqualAffine.delta,EqualAffine.offset,EqualAffine.offset,EqualAffine.row,EqualAffine.row,
    rename,exchange,exchange,List.length_map,List.length_map]
  change (((P 1).length:Int)-2-(((P 0).length:Int)-2))%2=1
  omega

def recognize (P : Rules) : Option Label :=
  match EqualSplit.recognize P with
  | some c => some c
  | none => EqualAffine.recognize (rename P)

theorem recognize_sound {c : Label} (h : recognize P=some c) : HasClass P c := by
  unfold recognize at h
  split at h
  next he => cases h;exact EqualSplit.recognize_sound he
  next =>
    have ht := EqualAffine.recognize_sound h
    intro m
    rw [←ht m,spectrum_iff_length,spectrum_iff_length]
    simp only [rename,exchange_length]

def CompleteOdd := ∀ Q : Rules, EqualAffine.checkRows Q=true →
  EqualAffine.delta Q%2=1 → ∃ c, EqualAffine.recognize Q=some c

theorem recognize_complete_of (h : CompleteOdd)
    (hc : P 2=[2]) (aa : (P 0).count 0=1) (ab : (P 0).count 1=1)
    (ba : (P 1).count 0=1) (bb : (P 1).count 1=1)
    (hl : 2 < (P 0).length ∨ 2 < (P 1).length)
    (hs : ∀ i : Bool, let w := P (if i then 1 else 0)
      (stripe false w).count 0 + (stripe false w).count 1 = 1) :
    ∃ c, recognize P=some c := by
  have hr : EqualSplit.rows P=true :=
    decide_eq_true ⟨hc,aa,ab,ba,bb,hs false,hs true⟩
  unfold recognize
  cases ht : EqualSplit.recognize P with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have hp : (P 0).length%2 ≠ (P 1).length%2 := by
      intro e
      rw [EqualSplit.recognize_complete hr e hl] at ht
      contradiction
    exact h _ (renamed_rows hr) (renamed_delta hp)

end ClockSpectra.EqualLink
