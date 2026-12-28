import SerialTag32.Gates

/-! A command that also acts on the six banks preceding the control ring.
Only its first pulse reaches those banks. The remaining pulses can flip them. -/
namespace SerialTag32
namespace Control

def extend (m : Mask) (d : Nat) : Mask :=
  fun i => if 512 < i then m i else digit true d i

def port (m : Mask) (c : Code) : List Mask :=
  extend m c.initial :: c.rest.map (digit false)

theorem selected_append (m : Mask) (p : Bool) (fr tail : Banks) :
    selectedEnd m p (fr ++ tail) = selectedEnd m (selectedEnd m p fr) tail := by
  induction fr generalizing p with
  | nil => rfl
  | cons hd t ih => obtain ⟨d,v⟩ := hd; simp only [List.cons_append, selectedEnd, ih]

theorem apply_append (m : Mask) (p q : Bool) (fr tail : Banks) :
    applyMask m p q (fr ++ tail) =
      applyMask m p q fr ++ applyMask m (selectedEnd m p fr) q tail := by
  induction fr generalizing p with
  | nil => rfl
  | cons hd t ih => obtain ⟨d,v⟩ := hd; simp only [List.cons_append, applyMask, selectedEnd, ih]

theorem masked_end (m : Mask) (d : Nat) {fr : Banks} (hf : high fr) (p : Bool) :
    selectedEnd (extend m d) p fr = selectedEnd m p fr := by
  induction fr generalizing p with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨j,v⟩ := hd
    have e : extend m d j = m j := by simp [extend, hf j v (by simp)]
    rw [selectedEnd, selectedEnd, e]
    exact ih (fun i w h => hf i w (by simp [h])) _

theorem masked_apply (m : Mask) (d : Nat) {fr : Banks} (hf : high fr) (p q : Bool) :
    applyMask (extend m d) p q fr = applyMask m p q fr := by
  induction fr generalizing p with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨j,v⟩ := hd
    have e : extend m d j = m j := by simp [extend, hf j v (by simp)]
    rw [applyMask, applyMask, e]
    rw [ih (fun i w h => hf i w (by simp [h]))]

theorem high_apply (m : Mask) {fr : Banks} (hf : high fr) (p q : Bool) :
    high (applyMask m p q fr) := by
  induction fr generalizing p with
  | nil => simp [high, applyMask]
  | cons hd t ih =>
    obtain ⟨j,v⟩ := hd
    intro i w h
    rw [applyMask, List.mem_cons] at h
    rcases h with h|h
    · cases h; exact hf j v (by simp)
    · exact ih (fun a u hu => hf a u (by simp [hu])) _ i w h

def leadingQ (c : Code) (x a : Bool) :=
  selectedEnd (digit true c.initial) x (registers a)

theorem begin_port (m : Mask) (c : Code) {fr : Banks} (hf : high fr)
    (r a : Bool) (v : Bits) (hv : Ring.Size (r::v)) :
    let x := selectedEnd m false fr ^^ r
    let q := leadingQ c x a
    pulse (extend m c.initial) (pack fr (r::v) (registers a)) =
      pack (applyMask m false q fr) (v ++ [x ^^ (!q)])
        (applyMask (digit true c.initial) x q (registers a)) := by
  let h := selectedEnd m false fr
  let x := h ^^ r
  have hd : extend m c.initial 512 = true := rfl
  have low : selectedEnd (extend m c.initial) x (registers a) = leadingQ c x a := rfl
  have par : selectedEnd (extend m c.initial) false (pack fr (r::v) (registers a)) =
      leadingQ c x a := by
    rw [pack, selected_append, masked_end m _ hf, selectedEnd, hd]
    simp only [↓reduceIte, Ring.fold_in _ (selectedEnd m false fr), (Ring.rotate r v hv).1]
    exact low
  dsimp only
  unfold pulse Packet.execute Packet.parityOf
  dsimp only
  rw [par]
  unfold pack
  rw [apply_append, masked_end m _ hf, masked_apply m _ hf, applyMask, hd]
  simp only [↓reduceIte, Ring.fold_in _ (selectedEnd m false fr), (Ring.rotate r v hv).1,
    Ring.selected _ _ _ _ hv]
  rw [Bool.xor_comm r (selectedEnd m false fr)]
  rfl

/-- A truth table on x also works when the control bit is preceded by an
arbitrary prefix parity. The external effect retains both parity values. -/
theorem port_transfer (m : Mask) (c : Code) {fr : Banks} (hf : high fr)
    (r a : Bool) (v : Bits) (hv : Ring.Size (r::v)) (x y : Bool) (out : Banks)
    (hx : (selectedEnd m false fr ^^ r) = x)
    (hc : implements c (registers a) x out y) :
    let q := leadingQ c x a
    play (port m c) (pack fr (r::v) (registers a)) =
      pack (flip (q ^^ (!(x ^^ y))) (applyMask m false q fr)) (v ++ [y]) out := by
  rw [port, play, begin_port m c hf r a v hv]
  dsimp only
  rw [hx, after_first _ (digit_tail _) (high_apply m hf _ _)]
  let q := leadingQ c x a
  let e := small (c.rest.map (digit false)) false
    (applyMask (digit true c.initial) x q (registers a))
  change (q ^^ e.1, e.2) = (!(x ^^ y),out) at hc
  have h := Prod.mk.inj hc
  have ha : (x ^^ (!q) ^^ e.1) = y := by
    rw [Bool.xor_assoc, Bool.not_xor, h.1]
    cases x <;> cases y <;> rfl
  have he : e.1 = (q ^^ (!(x ^^ y))) := by
    rw [← h.1, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  change pack (flip e.1 (applyMask m false q fr)) (v ++ [x ^^ (!q) ^^ e.1]) e.2 = _
  rw [ha, he, h.2]

end Control
end SerialTag32
