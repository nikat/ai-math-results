import SerialTag32.Ports

/-! Physical memory. Split the first ring between the A and v banks at
a fixed cut. The exchange proof also holds for unequal ring lengths. -/
namespace SerialTag32
namespace Memory
open Control

def front (t k : Bool) (n : Nat) (u b : Bits) : Banks :=
  [(2097152,[t]),(524288,[t]),(131072,[t]),(32768,k :: u.take n),
    (8192,u.drop n),(2048,b)]

theorem front_high (t k : Bool) (n : Nat) (u b : Bits) : high (front t k n u b) := by
  intro d v h
  simp [front] at h
  omega

def touch : Mask := fun d => decide (d = 32768 ∨ d = 8192 ∨ d = 2048)

theorem fold_append (p : Bool) (u v : Bits) :
    foldX p (u ++ v) = foldX (foldX p u) v := by
  induction u generalizing p <;> simp [foldX, *]

theorem fold_cut (p : Bool) (u : Bits) (n : Nat) :
    foldX (foldX p (u.take n)) (u.drop n) = foldX p u := by
  rw [← fold_append, List.take_append_drop]

theorem pref_take (p : Bool) (u : Bits) (n : Nat) :
    prefixes p (u.take n) = (prefixes p u).take n := by
  induction u generalizing p n with
  | nil => simp [prefixes]
  | cons x u ih => cases n <;> simp [prefixes, ih]

theorem pref_drop (p : Bool) (u : Bits) (n : Nat) :
    prefixes (foldX p (u.take n)) (u.drop n) = (prefixes p u).drop n := by
  induction u generalizing p n with
  | nil => simp [prefixes, foldX]
  | cons x u ih => cases n <;> simp [prefixes, foldX, ih]

theorem front_parity (t k : Bool) (n : Nat) (u b : Bits) :
    selectedEnd touch false (front t k n u b) = foldX (foldX k u) b := by
  change foldX (foldX (foldX (false ^^ k) (u.take n)) (u.drop n)) b = _
  rw [fold_cut, Bool.false_xor]

theorem front_flip (t k c : Bool) (n : Nat) (u b : Bits) :
    flip c (front t k n u b) =
      front (t ^^ c) (k ^^ c) n (toggled c u) (toggled c b) := by
  simp [front, Control.flip, toggled]

theorem front_apply (t k q : Bool) (n : Nat) (u b : Bits) :
    applyMask touch false q (front t k n u b) =
      front (t ^^ q) (k ^^ (!q)) n (replaceBank true k q u)
        (replaceBank true (foldX k u) q b) := by
  simp only [front, applyMask, touch, ↓reduceIte,
    replaceBank, toggled, prefixes, foldX, Bool.false_xor, List.map_cons, List.map_nil]
  simp [pref_take, pref_drop, fold_cut]

theorem front_effect (t k q s : Bool) (n : Nat) (u b : Bits) :
    flip s (applyMask touch false q (front t k n u b)) =
      front (t ^^ (q ^^ s)) (k ^^ (!(q ^^ s))) n (replaceBank true k (q ^^ s) u)
        (replaceBank true (foldX k u) (q ^^ s) b) := by
  rw [front_apply, front_flip]
  simp only [replaceBank, ↓reduceIte, Ring.compose, Bool.xor_assoc, Bool.not_xor]

def mem (t k : Bool) (u b : Bits) : Banks :=
  front t k (u.length - 1) (Ring.encode u) (Ring.encode b)

theorem mem_high (t k : Bool) (u b : Bits) : high (mem t k u b) :=
  front_high _ _ _ _ _

def capture (k a b r : Bool) := k ^^ a ^^ b ^^ r

theorem port_input (t k a b r : Bool) (u w : Bits)
    (hu : Ring.Size (a::u)) (hw : Ring.Size (b::w)) :
    (selectedEnd touch false (mem t k (a::u) (b::w)) ^^ r) = capture k a b r := by
  rw [mem, front_parity, Ring.fold_in _ k, (Ring.rotate a u hu).1,
      Ring.fold_in _ (k ^^ a), (Ring.rotate b w hw).1]
  rfl

theorem port_effect (t k a b r q : Bool) (u w : Bits)
    (hu : Ring.Size (a::u)) (hw : Ring.Size (b::w)) :
    let x := capture k a b r
    flip (q ^^ (!x)) (applyMask touch false q (mem t k (a::u) (b::w))) =
      mem (t ^^ (!x)) (k ^^ x) (u ++ [b ^^ r]) (w ++ [r]) := by
  dsimp only [mem]
  rw [front_effect, ← Bool.xor_assoc q q, Bool.xor_self, Bool.false_xor,
    Bool.not_not, Ring.fold_in _ k, (Ring.rotate a u hu).1,
    Ring.selected u a k _ hu, Ring.selected w b (k ^^ a) _ hw]
  have e : (a ^^ k ^^ capture k a b r) = (b ^^ r) ∧
      (b ^^ (k ^^ a) ^^ capture k a b r) = r := by
    cases k <;> cases a <;> cases b <;> cases r <;> exact ⟨rfl,rfl⟩
  simp [e.1,e.2]

end Memory
end SerialTag32
