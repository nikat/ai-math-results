import ClockSpectra.DoubleLumpCore

/-! Physical blocks for equal incidence. Each row retains its own order.
The position of the first emitted block is recorded in physical bits. -/
namespace ClockSpectra.EqualLump
open Profile DoubleLump

structure Row where
  z : Bool
  l : Nat
  m : Nat
  u : Nat
  v : Nat
abbrev Rows := Bool → Row
abbrev Order := Bool → Bool

def pack (f : Frame) (j : Bool) (m : Nat) := f j ++ C m ++ f (!j)
def down (f : Frame) (s : Order) (a : Rows) : Frame :=
  fun i => pack f (s i) (a i).m

structure Active (P : Rules) (f : Frame) (i j : Bool) (r : Row) : Prop where
  onRow : child P r.z (f i) = pad r.l (pack f j r.m) r.u
  offRow : child P (!r.z) (f i) = C r.v

def Together (P : Rules) (f : Frame) (s : Order) (a : Rows) :=
  ∀ i, Active P f i (s i) (a i)

variable {P : Rules} {f : Frame} {s : Order} {a : Rows}
theorem down_len (f : Frame) (s : Order) (a : Rows) (i) :
    (down f s a i).length = (f (s i)).length + (a i).m + (f (!(s i))).length := by
  simp [down,pack,Nat.add_assoc]

theorem down_H (hp : P 2 = [2]) (f : Frame) (s : Order) (a : Rows) (i) :
    H P (down f s a) i = H P f (s i) + (a i).m + H P f (!(s i)) := by
  simp only [H,down,pack,expand_add,expand_C hp,List.length_append,C_len]

theorem valid_down (h : Valid P f) (s : Order) (a : Rows) : Valid P (down f s a) := by
  refine ⟨h.copy,?_,?_⟩
  · intro i
    rw [down_len,down_H h.copy]
    have := h.positive (s i)
    have := h.positive (!(s i))
    omega
  · intro i;rw [down_len];have := h.nonempty (s i);omega

def mass (P : Rules) (f : Frame) := E P f false + E P f true
theorem down_E (h : Valid P f) (s : Order) (a : Rows) (i) :
    E P (down f s a) i = mass P f := by
  rw [E,down_H h.copy,down_len,h.eq,h.eq]
  unfold mass
  cases s i <;> simp <;> omega

def switch (P : Rules) (f : Frame) (s : Order) (a : Rows) (i : Bool) :=
  root P (f (s i) ++ C (a i).m)
def aligned (P : Rules) (f : Frame) (s : Order) (a : Rows) (i : Bool) :=
  ((a (s i)).z ^^ switch P f s a i) = (a (!(s i))).z

def mid (P : Rules) (f : Frame) (s : Order) (a : Rows) (i x : Bool) :=
  ((a i).m + (!(x ^^ root P (f (s i)))).toNat)/2

def descend (P : Rules) (f : Frame) (s : Order) (a : Rows) : Rows :=
  fun i =>
    let A := a (s i)
    let B := a (!(s i))
    ⟨A.z,A.l,A.u + mid P f s a i A.z + B.l,B.u,A.v + mid P f s a i (!A.z) + B.v⟩

instance (P f s a i) : Decidable (aligned P f s a i) := by unfold aligned;infer_instance

variable (h : Valid P f) (t : Together P f s a)

include h in
theorem down_child (s : Order) (a : Rows) (i x) :
    child P x (down f s a i) =
    child P x (f (s i)) ++ C (mid P f s a i x) ++
    child P (x ^^ switch P f s a i) (f (!(s i))) := by
  rw [down,pack,child_add,child_add,child_C h.copy]
  rfl

theorem flip (x y : Bool) : ((!x) ^^ y) = (!(x ^^ y)) := by cases x <;> cases y <;> rfl

include h t in
theorem descend_row (i : Bool) (ha : aligned P f s a i) :
    Active P (down f s a) i (s i) (descend P f s a i) := by
  unfold aligned at ha
  constructor
  · simp only [descend,down_child h,ha,(t _).onRow]
    simp only [pad,down,pack,List.append_assoc,← C_add]
  · simp only [descend,down_child h,flip,ha,(t _).offRow,C_add]

def Separated (P : Rules) (g : Frame) (i j : Bool) :=
  ∃ z l u r v, child P z (g i) = pad l (g j) u ∧ child P (!z) (g i) = pad r (g (!j)) v

include h t in
theorem descend_split (i : Bool) (ha : ¬ aligned P f s a i) :
    Separated P (down f s a) i (s i) := by
  have e : ((a (s i)).z ^^ switch P f s a i) = (!(a (!(s i))).z) :=
    (by decide : ∀ x y : Bool, x ≠ y → x = (!y)) _ _ ha
  let A := a (s i)
  let B := a (!(s i))
  refine ⟨A.z,A.l,A.u+(mid P f s a i A.z+B.v),A.v+mid P f s a i (!A.z)+B.l,B.u,?_,?_⟩
  · rw [down_child h]
    simp only [A,B,e,(t _).onRow,(t _).offRow,pad,down,List.append_assoc,← C_add]
  · rw [down_child h,flip]
    simp only [A,B,e,Bool.not_not,(t _).onRow,(t _).offRow,pad,down,List.append_assoc,← C_add]

end ClockSpectra.EqualLump
