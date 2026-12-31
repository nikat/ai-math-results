import MSSC.PowerLoop
import MSSC.LastRound

/-! A single fixed prefix for the empty universe at every signed width.
The two entries are read from cells 2 and 3. The prefix writes all three
words of the last-round tape without assuming a preallocated workspace. -/
namespace MSSC.RAM

private theorem scalar_div {s : State} {p : Program} {i j k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .div i j k)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (eq : s.mem j / s.mem k = v) : step p s = written s i v := by
  subst v
  exact binary_step live op rfl a b c d

private def emptyMask : Index 0 := ⟨0, by decide⟩

private theorem only_mask (i : Index 0) : i = emptyMask := by
  apply Fin.ext
  have hi : i.val < 1 := i.isLt
  exact Nat.eq_zero_of_le_zero (by omega)

private theorem scalar_record {β : Nat} {f g : Table 0} {t : State}
    (x y : Int) (left : x = f emptyMask + 2^β) (right : y = g emptyMask + 2^β)
    (pref : t.mem 67 = x/2 + y/2)
    (zero : t.mem 68 = (2 - (x%2 + y%2))/2)
    (one : t.mem 69 = (x%2 + y%2)%2) : LastTape t β f g := by
  have valid : Valid emptyMask emptyMask := Nat.and_self _
  have tag (b : Int) : HasLastTag β f g emptyMask (t.mem 67) b ↔ x%2+y%2=b := by
    constructor
    · rintro ⟨i, _, _, eq⟩
      rw [only_mask i, only_mask (other emptyMask emptyMask), ← left, ← right] at eq
      exact eq
    · intro eq
      refine ⟨emptyMask, valid, ?_, ?_⟩
      · rw [only_mask (other emptyMask emptyMask), pref, left, right]
        rfl
      · rw [only_mask (other emptyMask emptyMask), ← left, ← right]
        exact eq
  constructor
  · intro i
    rw [only_mask i]
    have eq (a : Index 0) :
        halfTable β f a + halfTable β g (other emptyMask a) = t.mem 67 := by
      rw [only_mask a, only_mask (other emptyMask emptyMask), pref, left, right]
      rfl
    exact ⟨⟨emptyMask, valid, eq emptyMask⟩, fun a _ => Int.le_of_eq (eq a).symm⟩
  · intro i
    rw [only_mask i]
    change FlagFor (t.mem 68) (HasLastTag β f g emptyMask (t.mem 67) 0)
    rw [tag, zero]
    unfold FlagFor
    omega
  · intro i
    rw [only_mask i]
    change FlagFor (t.mem 69) (HasLastTag β f g emptyMask (t.mem 67) 1)
    rw [tag, one]
    unfold FlagFor
    omega

/-- For shifted operands x and y, let h be the sum of their floor halves.
The tag r = x+y-2h belongs to {0,1,2}. Its zero indicator is (2-r)/2,
and its one indicator is the remainder of r on division by two. -/
private def scalarBody : Program :=
  [.add 60 2 55, .add 61 3 55, .div 62 60 69, .div 63 61 69,
   .add 67 62 63, .add 64 60 61, .add 65 67 67, .sub 66 64 65,
   .sub 68 69 66, .div 68 68 69, .div 65 66 69, .add 65 65 65, .sub 69 66 65]

set_option maxHeartbeats 1000000 in
private theorem scalar_body {s : State} {p : Program} {β : Nat} {f g : Table 0}
    (code : Contains p s.pc scalarBody) (hf : Bounded β f) (hg : Bounded β g)
    (live : s.halted = false) (regs : FitsAddr s 69) (w : β+10 ≤ s.width)
    (left : s.mem 2 = f emptyMask) (right : s.mem 3 = g emptyMask)
    (shift : s.mem 55 = 2^β) (two : s.mem 69 = 2) :
    let t := run p s 13
    Effects s t 13 ∧ t.mem 0 = s.mem 0 ∧ t.mem 1 = s.mem 1 ∧ LastTape t β f g := by
  let x := f emptyMask + 2^β
  let y := g emptyMask + 2^β
  let h := x/2 + y/2
  let r := x+y-(h+h)
  have hx := hf emptyMask
  have hy := hg emptyMask
  have bound : (2:Int)^(β+2) = 2^β * 4 := by rw [Int.pow_add]; rfl
  have small {v : Int} (lo : 0 ≤ v) (hi : v ≤ 2^β*4) : FitsData s v := by
    apply data_bound (β+2) (by omega) <;> omega
  have fetch := fun i (hi : i < 13) => code i hi
  have reg := fun i (hi : i ≤ 69) => regs.down hi
  let t1 := written s 60 (x)
  let t2 := written t1 61 (y)
  let t3 := written t2 62 (x/2)
  let t4 := written t3 63 (y/2)
  let t5 := written t4 67 (h)
  let t6 := written t5 64 (x+y)
  let t7 := written t6 65 (h+h)
  let t8 := written t7 66 (r)
  let t9 := written t8 68 (2-r)
  let t10 := written t9 68 ((2-r)/2)
  let t11 := written t10 65 (r/2)
  let t12 := written t11 65 (r/2+r/2)
  let t13 := written t12 69 (r-(r/2+r/2))
  have post1 : run p s 1 = t1 := by
    apply add_step (s := s) (v := x) live (fetch 0 (by decide))
      (reg 60 (by decide)) (reg 2 (by decide)) (reg 55 (by decide)) (small (by omega) (by omega))
    simp [left, shift, x]
  have post2 : run p s 2 = t2 := by
    rw [run, post1]
    apply add_step (s := t1) (v := y) live (fetch 1 (by decide))
      (reg 61 (by decide)) (reg 3 (by decide)) (reg 55 (by decide)) (small (by omega) (by omega))
    simp [t1, written, right, shift, y]
  have post3 : run p s 3 = t3 := by
    rw [run, post2]
    apply scalar_div (s := t2) (v := x/2) live (fetch 2 (by decide))
      (reg 62 (by decide)) (reg 60 (by decide)) (reg 69 (by decide)) (small (by omega) (by omega))
    simp [t1, t2, written, two]
  have post4 : run p s 4 = t4 := by
    rw [run, post3]
    apply scalar_div (s := t3) (v := y/2) live (fetch 3 (by decide))
      (reg 63 (by decide)) (reg 61 (by decide)) (reg 69 (by decide)) (small (by omega) (by omega))
    simp [t1, t2, t3, written, two]
  have post5 : run p s 5 = t5 := by
    rw [run, post4]
    apply add_step (s := t4) (v := h) live (fetch 4 (by decide))
      (reg 67 (by decide)) (reg 62 (by decide)) (reg 63 (by decide)) (small (by omega) (by omega))
    simp [t3, t4, written, h]
  have post6 : run p s 6 = t6 := by
    rw [run, post5]
    apply add_step (s := t5) (v := x+y) live (fetch 5 (by decide))
      (reg 64 (by decide)) (reg 60 (by decide)) (reg 61 (by decide)) (small (by omega) (by omega))
    simp [t1, t2, t3, t4, t5, written]
  have post7 : run p s 7 = t7 := by
    rw [run, post6]
    apply add_step (s := t6) (v := h+h) live (fetch 6 (by decide))
      (reg 65 (by decide)) (reg 67 (by decide)) (reg 67 (by decide)) (small (by omega) (by omega))
    simp [t5, t6, written]
  have post8 : run p s 8 = t8 := by
    rw [run, post7]
    apply sub_step (s := t7) (v := r) live (fetch 7 (by decide))
      (reg 66 (by decide)) (reg 64 (by decide)) (reg 65 (by decide)) (small (by omega) (by omega))
    simp [t6, t7, written, r]
  have post9 : run p s 9 = t9 := by
    rw [run, post8]
    apply sub_step (s := t8) (v := 2-r) live (fetch 8 (by decide))
      (reg 68 (by decide)) (reg 69 (by decide)) (reg 66 (by decide)) (small (by omega) (by omega))
    simp [t1, t2, t3, t4, t5, t6, t7, t8, written, two]
  have post10 : run p s 10 = t10 := by
    rw [run, post9]
    apply scalar_div (s := t9) (v := (2-r)/2) live (fetch 9 (by decide))
      (reg 68 (by decide)) (reg 68 (by decide)) (reg 69 (by decide)) (small (by omega) (by omega))
    simp [t1, t2, t3, t4, t5, t6, t7, t8, t9, written, two]
  have post11 : run p s 11 = t11 := by
    rw [run, post10]
    apply scalar_div (s := t10) (v := r/2) live (fetch 10 (by decide))
      (reg 65 (by decide)) (reg 66 (by decide)) (reg 69 (by decide)) (small (by omega) (by omega))
    simp [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, written, two]
  have post12 : run p s 12 = t12 := by
    rw [run, post11]
    apply add_step (s := t11) (v := r/2+r/2) live (fetch 11 (by decide))
      (reg 65 (by decide)) (reg 65 (by decide)) (reg 65 (by decide)) (small (by omega) (by omega))
    simp [t11, written]
  have post13 : run p s 13 = t13 := by
    rw [run, post12]
    apply sub_step (s := t12) (v := r-(r/2+r/2)) live (fetch 12 (by decide))
      (reg 69 (by decide)) (reg 66 (by decide)) (reg 65 (by decide)) (small (by omega) (by omega))
    simp [t8, t9, t10, t11, t12, written]
  rw [post13]
  refine ⟨⟨rfl,live,?_,rfl,rfl,rfl⟩, ?_, ?_, ?_⟩
  · simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, written]
    omega
  · simp [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, written]
  · simp [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, written]
  · apply scalar_record x y rfl rfl
    · simp [t5,t6,t7,t8,t9,t10,t11,t12,t13,written,h]
    · simp [t10,t11,t12,t13,written]
      omega
    · simp [t13,written]
      omega

/-- The literal both reserves the last tape cell and supplies the divisor.
The final subtraction replaces it with the one flag. -/
def scalarCode : Program :=
  [.literal 69 2] ++ (powLoop 1 55 1 ++ scalarBody)

def scalarSteps (β : Nat) := 18 + 3*β

private def scalarStart (β : Nat) (f g : Table 0) : State :=
  let s := initial 0 β f g
  { s with mem := fun j => if j = 69 then 2 else s.mem j
           pc := 1, high := 70, width := β+10, elapsed := (β+10)^2 }

private theorem scalar_start {p : Program} {β : Nat} {f g : Table 0}
    (code : Contains p 0 scalarCode) :
    run p (initial 0 β f g) 1 = scalarStart β f g := by
  have op : p.getD 0 .stop = .literal 69 2 := code 0 (by decide)
  have room : (69 : Nat).log2 + 2 ≤ β+10 := by
    rw [show (69 : Nat).log2 = 6 from by decide]
    omega
  have bits : (2 : Int).natAbs.log2 + 2 ≤ β+10 := by
    rw [show (2 : Int).natAbs.log2 = 1 from by decide]
    omega
  simp only [run, step, initial, Bool.false_eq_true, ↓reduceIte, op, execute, put, touch,
    scalarStart, Nat.zero_add, Nat.max_eq_left room, Nat.max_eq_left bits]
  rfl

/-- Starting at the actual input, the machine executes the entire tape
producer in time linear in the width parameter measured in instructions. -/
theorem scalarCode_exact {p : Program} {β : Nat} {f g : Table 0}
    (code : Contains p 0 scalarCode) (hf : Bounded β f) (hg : Bounded β g) :
    let t := run p (initial 0 β f g) (scalarSteps β)
    t.pc = scalarCode.length ∧ t.halted = false ∧ t.mem 0 = 0 ∧ t.mem 1 = ↑β ∧
    LastTape t β f g ∧ t.width = β+10 ∧ t.high = 70 ∧
    t.elapsed = scalarSteps β * (β+10)^2 := by
  let u := scalarStart β f g
  let v := run p u (powSteps β)
  have head := scalar_start (β := β) (f := f) (g := g) code
  unfold scalarCode at code
  have room : FitsAddr u 69 := by
    change 69+1 ≤ 70 ∧ (69 : Nat).log2 + 2 ≤ β+10
    rw [show (69 : Nat).log2 = 6 from by decide]
    omega
  have powcode : Contains p u.pc (powLoop u.pc 55 1) := code.right.left
  obtain ⟨pc,live,high,width,time,shift,keep⟩ :=
    powLoop_correct (m := β) powcode rfl (room.down (by decide : 59 ≤ 69))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change β+2 ≤ β+10; omega) rfl
  have body : Contains p v.pc scalarBody := by
    rw [show v.pc = 8 from pc]
    exact code.right.right
  have w : v.width = β+10 := width
  have vr : FitsAddr v 69 := by
    unfold FitsAddr
    rw [show v.high = u.high from high, show v.width = u.width from width]
    exact room
  have zero : v.mem 0 = 0 := keep 0 (by decide) (by decide) (by decide)
  have one : v.mem 1 = ↑β := keep 1 (by decide) (by decide) (by decide)
  have left : v.mem 2 = f emptyMask := keep 2 (by decide) (by decide) (by decide)
  have right : v.mem 3 = g emptyMask := keep 3 (by decide) (by decide) (by decide)
  have two : v.mem 69 = 2 := keep 69 (by decide) (by decide) (by decide)
  obtain ⟨ef,z,o,tape⟩ := scalar_body body hf hg live vr (Nat.le_of_eq w.symm)
    left right shift two
  rw [show scalarSteps β = (1 + powSteps β) + 13 by unfold scalarSteps powSteps; omega,
    run_append_steps, run_append_steps p _ 1, head]
  refine ⟨ef.next.trans ?_, ef.live, z.trans zero, o.trans one, tape, ef.width.trans w,
    ef.high.trans high, ef.time.trans ?_⟩
  · rw [show v.pc = 8 from pc]
    rfl
  · have clock : v.elapsed = (β+10)^2 + powSteps β * (β+10)^2 := time
    rw [clock, w, Nat.add_mul, Nat.add_mul, Nat.one_mul]

theorem scalarCode_correct {p : Program} {β : Nat} {f g : Table 0}
    (code : Contains p 0 scalarCode) (hf : Bounded β f) (hg : Bounded β g) :
    let t := run p (initial 0 β f g) (scalarSteps β)
    t.pc = scalarCode.length ∧ t.halted = false ∧ t.mem 0 = 0 ∧ t.mem 1 = ↑β ∧
    LastTape t β f g ∧ t.width = β+10 ∧ t.high = 70 := by
  obtain ⟨pc,live,z,o,tape,w,h,_⟩ := scalarCode_exact code hf hg
  exact ⟨pc,live,z,o,tape,w,h⟩

end MSSC.RAM
