import ClockSpectra.EqualAffineBalance

/-! Positive identities when the Gray obstruction vanishes. The gaps
between successive source tokens are nonnegative. Under either input
the two sources remain complementary, with exactly the required new
gap. This avoids inverse actions and cyclic conjugation. -/
namespace ClockSpectra.EqualAffine

def distance (P : Rules) (r : Bool) : Int :=
  let i := pos P false false
  let j := pos P true true
  if r then offset P true + i - j else offset P false + j - i

def bridge (P : Rules) (r : Bool) := (distance P r).toNat
def copies (n : Nat) : W := List.replicate n 0
def pairWord (P : Rules) (r : Bool) (l u : Nat) :=
  copies l ++ (letter r :: (copies (bridge P r) ++ (letter (!r) :: copies u)))
def Paired (P : Rules) (w : W) : Prop :=
  ∃ r l u, w = pairWord P r l u ∧ l+u = bridge P (!r)

variable {P : Rules} {w : W}

theorem Layout.bounds (h : Layout P) (r c : Bool) :
    -1 ≤ pos P r c ∧ pos P r c ≤ offset P r := by
  have hl := h.len r c
  constructor
  · unfold pos; cases bit P r c <;> simp <;> omega
  · omega

theorem Layout.bridge_cast (h : Layout P) (hk : K P = 0) (r : Bool) :
    (bridge P r : Int) = distance P r := by
  have ha := h.bounds false false
  have hb := h.bounds false true
  have hc := h.bounds true false
  have hd := h.bounds true true
  have he := h.odd_gap false
  have hf := h.odd_gap true
  unfold gap at he hf
  unfold K D delta err gap at hk
  unfold bridge distance
  cases r <;> simp <;> omega

theorem Layout.bridge_sum (h : Layout P) (hk : K P = 0) (r : Bool) :
    (bridge P r:Int) + bridge P (!r) = offset P r + offset P (!r) := by
  rw [h.bridge_cast hk,h.bridge_cast hk]
  cases r <;> simp [distance] <;> omega

theorem Layout.bridge_change (h : Layout P) (hk : K P = 0) (r c : Bool) :
    offset P r - pos P r c + bridge P r + pos P (!r) (!c) = 2*(bridge P c:Int) := by
  rw [h.bridge_cast hk,h.bridge_cast hk]
  unfold K D delta err gap at hk
  cases r <;> cases c <;> simp [distance] <;> omega

theorem copies_add (l u : Nat) : copies l ++ copies u = copies (l+u) := by
  unfold copies
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ (n := l+u),
      List.cons_append,ih]

theorem Layout.copies_flat (h : Layout P) (l : Nat) : (copies l).flatMap P = copies l := by
  unfold copies
  induction l with
  | zero => rfl
  | succ l ih => simp [List.replicate_succ,h.copy,ih]

theorem Layout.carry (h : Layout P) (l : Nat) (x : Bool) :
    ∃ k, sec P (copies l) x = copies k ∧
      2*(k:Int) = (l:Int)+x.toNat-(out P (copies l) x).toNat := by
  induction l generalizing x with
  | zero => exact ⟨0,rfl,by simp [out,copies]⟩
  | succ l ih =>
    obtain ⟨k,hk,he⟩ := ih (!x)
    refine ⟨x.toNat+k,?_,?_⟩
    · rw [show copies (l+1) = 0 :: copies l from List.replicate_succ,
        h.sec_copy,hk,← copies_add]; rfl
    · rw [show copies (l+1) = 0 :: copies l from List.replicate_succ,out_cons,h.copy]
      cases x <;> simp at he ⊢ <;> omega

theorem Layout.pair_length (h : Layout P) (hk : K P = 0) (hw : Paired P w) :
    ((w.flatMap P).length:Int) = 2*w.length ∧
      (w.length:Int) = offset P false + offset P true + 2 := by
  obtain ⟨r,l,u,rfl,hu⟩ := hw
  have hs := h.bridge_sum hk r
  simp only [pairWord,List.flatMap_append,List.flatMap_cons,h.copies_flat,List.length_append,
    List.length_cons]
  cases r <;> simp [offset,row,copies] at hu hs ⊢ <;> omega

theorem Layout.pair_step (h : Layout P) (hk : K P = 0) (hw : Paired P w) (x : Bool) :
    Paired P (sec P w x) := by
  have hw' := h.pair_length hk hw
  have hs : (sec P w x).length = w.length := by
    have ht := stripe_lengths (w.flatMap P)
    unfold sec child;cases x <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  obtain ⟨r,l,u,rfl,hu⟩ := hw
  let z := out P (copies l) x
  let c := pick P r z
  let y := z ^^ parity (row P r)
  let v := out P (copies (bridge P r)) y
  obtain ⟨a,ha,_⟩ := h.carry l x
  obtain ⟨b,hb,he⟩ := h.carry (bridge P r) y
  obtain ⟨d,hd,_⟩ := h.carry u (v ^^ parity (row P (!r)))
  have hc : bit P r c = z := h.active r z
  have hl := h.len r c
  rw [hc] at hl
  have ht : ((y.toNat : Int)) = (z ^^ parity (row P r)).toNat := rfl
  have hm : v = bit P (!r) (!c) ∧
      right P r c + b + left P (!r) (!c) = bridge P c := by
    have hj := h.bridge_change hk r c
    rw [← ht] at hl
    change _ = _ + _ - (v.toNat:Int) at he
    unfold pos at hj
    rw [pos,hc] at hl
    rw [hc] at hj
    cases ev : v <;> cases et : bit P (!r) (!c) <;> simp [ev,et] at he hj ⊢ <;> omega
  have hv : pick P (!r) v = !c := by
    rw [hm.1,pick]
    cases c <;> simp [h.flip]
  let i := a + left P r c
  let j := right P (!r) (!c) + d
  have eq : sec P (pairWord P r l u) x = pairWord P c i j := by
    rw [pairWord,sec_cat,ha,h.sec_source]
    change copies a ++ (pieces (letter c) (left P r c) (right P r c) ++
      sec P (copies (bridge P r) ++ letter (!r)::copies u) y) = _
    rw [sec_cat,hb,h.sec_source]
    change copies a ++ (pieces (letter c) (left P r c) (right P r c) ++
      (copies b ++ (pieces (letter (pick P (!r) v)) (left P (!r) (pick P (!r) v))
        (right P (!r) (pick P (!r) v)) ++
        sec P (copies u) (v ^^ parity (row P (!r)))))) = _
    rw [hv,hd]
    unfold pairWord i j
    rw [← hm.2,← copies_add,← copies_add,← copies_add,← copies_add]
    simp only [pieces,copies,List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨c,i,j,eq,?_⟩
  rw [eq] at hs
  have hc' := h.bridge_sum hk c
  have hw'' := hw'.2
  simp [pairWord,copies] at hs hw''
  cases ec : c <;> simp [ec] at hs hc' ⊢ <;> omega

theorem Layout.pair_id (h : Layout P) (hk : K P = 0) (hw : Paired P w) : IdWord P w := by
  refine ⟨h.bounded w,?_⟩
  intro xs
  induction xs generalizing w with
  | nil =>
    have he := (h.pair_length hk hw).1
    rw [run];simp [parity,zero,-List.length_flatMap];omega
  | cons x xs ih =>
    rw [run,sweep_stripe]
    have hv := h.pair_step hk hw (!x)
    unfold sec child at hv
    rw [Bool.not_not] at hv
    exact ih hv

theorem Layout.positive (h : Layout P) (hk : K P = 0) :
    TokenLength P zero (bridge P false + bridge P true + 2) := by
  exact ⟨pairWord P false 0 (bridge P true),by simp [pairWord,copies];omega,
    h.pair_id hk ⟨false,0,_,rfl,by simp⟩⟩

end ClockSpectra.EqualAffine
