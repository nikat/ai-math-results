import MSSC.OutputLoop

/-! Convert arbitrary integer counts in the last two slots of each record
to presence bits. The loop uses three temporary registers and no extra tape.
Division is total in this model, so dividing a word by itself sends exactly
zero to zero and every other word to one. -/
namespace MSSC.RAM

private def normInit : Program := [.div 50 57 58, .div 51 59 58]

private def normWord : Program :=
  [.add 50 50 58, .load 52 50, .div 52 52 52, .store 50 52]

private def normBody (entry : Nat) : Program :=
  normWord ++ (normWord ++ [.add 50 50 58, .add 51 51 58, .jumpLE 51 entry])

def normalize (entry : Nat) : Program := normInit ++ normBody (entry + 2)

def normalizeSteps (n : Nat) := 2 + 11 * 2^n

namespace Norm

private def bit (x : Int) : Int := if x = 0 then 0 else 1

private theorem div_bit (x : Int) : x / x = bit x := by
  by_cases h : x = 0
  · simp [bit, h]
  · exact (Int.ediv_self h).trans (by simp [bit, h])

private theorem logs {j n : Nat} (h : j ≤ 64 + 6 * 2^n) : j.log2 ≤ n+7 := by
  have pos := Nat.pow_pos (n := n) (by decide : 0 < 2)
  have a : j ≤ 2^(n+7) := by rw [Nat.pow_add]; omega
  by_cases z : j = 0
  · simp [z]
  · have nz : 2^(n+7) ≠ (0 : Nat) := Nat.ne_of_gt (Nat.pow_pos (by decide))
    have le := (Nat.le_log2 nz).mpr (Nat.le_trans (Nat.log2_self_le z) a)
    rw [Nat.log2_two_pow] at le
    exact le

private theorem addr {n β j : Nat} {s : State} (r : OutputRoom s n β)
    (h : j < 64 + 6 * 2^n) : FitsAddr s j :=
  ⟨Nat.le_trans h r.high, Nat.le_trans (Nat.add_le_add_right (logs (Nat.le_of_lt h)) 2) r.addressBits⟩

private theorem fits {n β : Nat} {s : State} (r : OutputRoom s n β)
    {x : Int} (h : x.natAbs ≤ 64 + 6 * 2^n) : FitsData s x :=
  Nat.le_trans (Nat.add_le_add_right (logs h) 2) r.addressBits

private theorem fitsBit {n β : Nat} {s : State} (r : OutputRoom s n β)
    (x : Int) : FitsData s (bit x) := by
  apply fits r
  unfold bit
  split <;> omega

private def write (s : State) (dst : Nat) (v : Int) : State :=
  { s with mem := fun i => if i = dst then v else s.mem i
           pc := s.pc + 1
           elapsed := s.elapsed + s.width ^ 2 }

private theorem binary {s : State} {p : Program} {i j k : Nat} {v : Int} {op : Op}
    (live : s.halted = false) (atPc : p.getD s.pc .stop = op)
    (action : execute s op = put (touch (touch {s with pc := s.pc+1} j) k) i v)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v) :
    step p s = write s i v := by
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, atPc, action, put, touch, write,
    Nat.max_eq_left a.1, Nat.max_eq_left a.2, Nat.max_eq_left b.1, Nat.max_eq_left b.2,
    Nat.max_eq_left c.1, Nat.max_eq_left c.2, Nat.max_eq_left (show v.natAbs.log2 + 2 ≤ s.width from d)]

private theorem divStep {s : State} {p : Program} {i j k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .div i j k)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (eq : s.mem j / s.mem k = v) : step p s = write s i v := by
  subst v
  exact binary live op rfl a b c d

private theorem inc {s : State} {p : Program} {i : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .add i i 58)
    (a : FitsAddr s i) (b : FitsAddr s 58) (d : FitsData s v)
    (eq : s.mem i + s.mem 58 = v) : step p s = write s i v := by
  subst v
  exact binary live op rfl a a b d

private theorem load {s : State} {p : Program} {k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .load 52 50)
    (a : FitsAddr s 52) (b : FitsAddr s 50) (c : FitsAddr s k) (d : FitsData s v)
    (ptr : s.mem 50 = ↑k) (eq : s.mem k = v) : step p s = write s 52 v := by
  subst v
  apply binary live op _ a b c d
  simp only [execute, ptr, Int.toNat_natCast]

private theorem store {s : State} {p : Program} {k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .store 50 52)
    (a : FitsAddr s k) (b : FitsAddr s 50) (c : FitsAddr s 52) (d : FitsData s v)
    (ptr : s.mem 50 = ↑k) (eq : s.mem 52 = v) : step p s = write s k v := by
  subst v
  apply binary live op _ a b c d
  simp only [execute, ptr, Int.toNat_natCast]

private structure At (a s : State) (n β k : Nat) : Prop where
  live : s.halted = false
  room : OutputRoom s n β
  regs : OutputRegisters s n β 0 0
  ptr : s.mem 50 = ↑(recordAddr n k)
  ctr : s.mem 51 = loopCounter n k
  tape : ∀ (i : Index n) (d : Nat), d ≤ 2 →
    let j := recordAddr n i.val + d
    s.mem j = if i.val < k ∧ 0 < d then bit (a.mem j) else a.mem j

private theorem init {s : State} {p : Program} {n β : Nat}
    (code : Contains p s.pc normInit) (live : s.halted = false)
    (room : OutputRoom s n β) (regs : OutputRegisters s n β 0 0) :
    let t := run p s 2
    Effects s t 2 ∧ At s t n β 0 := by
  have reg := fun j (hj : j ≤ 59) => addr (j := j) room (by omega)
  let s₁ := write s 50 ↑(recordAddr n 0)
  let s₂ := write s₁ 51 (loopCounter n 0)
  have h₁ : run p s 1 = s₁ := by
    apply divStep (s := s) live (code 0 (by decide)) (reg 50 (by decide))
      (reg 57 (by decide)) (reg 58 (by decide)) (fits room (by unfold recordAddr; omega))
    simp [regs.src, regs.one]
  have h₂ : run p s 2 = s₂ := by
    rw [run, h₁]
    apply divStep (s := s₁) live (code 1 (by decide)) (reg 51 (by decide))
      (reg 59 (by decide)) (reg 58 (by decide)) (fits room (by unfold loopCounter; omega))
    simp [s₁, write, regs.counter, regs.one]
  rw [h₂]
  refine ⟨⟨rfl, live, ?_, rfl, rfl, rfl⟩, live, ⟨room.high,room.addressBits,room.dataBits⟩,
    ⟨regs.offset,regs.dst,regs.src,regs.one,regs.counter⟩, rfl, rfl, ?_⟩
  · simp only [s₂,s₁,write]
    omega
  · intro i d _
    have h : 64 ≤ recordAddr n i.val + d := by unfold recordAddr; omega
    simp [s₂,s₁,write, show recordAddr n i.val + d ≠ 50 by omega,
      show recordAddr n i.val + d ≠ 51 by omega]

private theorem word {s : State} {p : Program} {n β a : Nat} {v : Int}
    (code : Contains p s.pc normWord) (live : s.halted = false)
    (room : OutputRoom s n β) (one : s.mem 58 = 1)
    (ptr : s.mem 50 = ↑a) (lo : 64 ≤ a) (hi : a+1 < 64 + 6 * 2^n)
    (fit : FitsData s v) (read : s.mem (a+1) = v) :
    let t := run p s 4
    Effects s t 4 ∧ t.mem 50 = ↑(a+1) ∧ t.mem (a+1) = bit v ∧
    ∀ j, j ≠ 50 → j ≠ 52 → j ≠ a+1 → t.mem j = s.mem j := by
  have reg := fun j (hj : j ≤ 59) => addr (j := j) room (by omega)
  have ad := addr room hi
  have neq₁ : a+1 ≠ 50 := by omega
  let s₁ := write s 50 ↑(a+1)
  let s₂ := write s₁ 52 v
  let s₃ := write s₂ 52 (bit v)
  let s₄ := write s₃ (a+1) (bit v)
  have h₁ : run p s 1 = s₁ := by
    apply inc (s := s) live (code 0 (by decide)) (reg 50 (by decide))
      (reg 58 (by decide)) (fits room (by omega))
    simp [ptr, one]
  have h₂ : run p s 2 = s₂ := by
    rw [run, h₁]
    apply load (s := s₁) live (code 1 (by decide)) (reg 52 (by decide))
      (reg 50 (by decide)) ad fit rfl
    simp [s₁, write, neq₁, read]
  have h₃ : run p s 3 = s₃ := by
    rw [run, h₂]
    have r := reg 52 (by decide)
    apply divStep (s := s₂) live (code 2 (by decide)) r r r (fitsBit room v)
    exact div_bit v
  have h₄ : run p s 4 = s₄ := by
    rw [run, h₃]
    exact store (s := s₃) live (code 3 (by decide)) ad (reg 50 (by decide))
      (reg 52 (by decide)) (fitsBit room v) rfl rfl
  rw [h₄]
  refine ⟨⟨rfl,live,?_,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · simp only [s₄,s₃,s₂,s₁,write]
    omega
  · simp [s₄,s₃,s₂,s₁,write,Ne.symm neq₁]
  · simp [s₄,write]
  · intro j h₁ h₂ h₃
    simp [s₄,s₃,s₂,s₁,write,h₁,h₂,h₃]

private theorem room_after {s t : State} {n β u : Nat}
    (r : OutputRoom s n β) (e : Effects s t u) : OutputRoom t n β :=
  ⟨e.high.symm ▸ r.high,e.width.symm ▸ r.addressBits,e.width.symm ▸ r.dataBits⟩

private theorem body {a s : State} {p : Program} {n β k : Nat}
    (code : Contains p s.pc (normBody s.pc))
    (h : At a s n β k) (more : k < 2^n)
    (fitsA : ∀ i : Index n, FitsData a (a.mem (recordAddr n i.val + 1)) ∧
      FitsData a (a.mem (recordAddr n i.val + 2))) (width : s.width = a.width) :
    let t := run p s 10
    Effects s t 10 ∧ At a t n β (k+1) := by
  unfold normBody at code
  let u := run p s 4
  let v := run p u 4
  let x := recordAddr n k
  have lo : 64 ≤ x := by unfold x recordAddr; omega
  have hi : x+3 ≤ 64 + 6 * 2^n := by unfold x recordAddr; omega
  have data (d : Nat) (hd : d ≤ 2) : s.mem (x+d) = a.mem (x+d) := by
    simpa [x] using h.tape ⟨k,more⟩ d hd
  have cf := fitsA ⟨k,more⟩
  have fit₁ : FitsData s (a.mem (x+1)) := by unfold FitsData; rw [width]; exact cf.1
  obtain ⟨e₁,ptr₁,set₁,frame₁⟩ :=
    word code.left h.live h.room h.regs.one h.ptr lo (by change x+1 < _; omega)
      fit₁ (data 1 (by decide))
  have code₂ : Contains p u.pc normWord := by
    rw [show u.pc = s.pc + 4 from e₁.next]
    exact code.right.left
  have one₁ : u.mem 58 = 1 :=
    (frame₁ 58 (by decide) (by decide) (by change 58 ≠ x+1; omega)).trans h.regs.one
  have fit₂ : FitsData u (a.mem (x+2)) := by
    unfold FitsData
    rw [show u.width = s.width from e₁.width, width]
    exact cf.2
  have read₂ : u.mem (x+2) = a.mem (x+2) :=
    (frame₁ _ (by omega) (by omega) (by change x+2 ≠ x+1; omega)).trans (data 2 (by decide))
  obtain ⟨e₂,ptr₂,set₂,frame₂⟩ :=
    word (a := x+1) code₂ e₁.live (room_after h.room e₁) one₁ ptr₁ (by omega)
      (by omega) fit₂ read₂
  have e : Effects s v 8 := e₁.trans e₂
  have keep (j : Nat) (hj : j ≠ 50) (hj' : j ≠ 52) (h₁ : j ≠ x+1) (h₂ : j ≠ x+2) :
      v.mem j = s.mem j := (frame₂ j hj hj' h₂).trans (frame₁ j hj hj' h₁)
  have save (j : Nat) (hj : 51 = j ∨ 55 ≤ j) (hj' : j ≤ 59) : v.mem j = s.mem j :=
    keep _ (by omega) (by omega) (by omega) (by omega)
  have new₁ : v.mem (x+1) = bit (a.mem (x+1)) :=
    (frame₂ _ (by omega) (by omega) (by omega)).trans set₁
  have new₂ : v.mem (x+2) = bit (a.mem (x+2)) := set₂
  have reg := fun j (hj : j ≤ 59) => addr (j := j) (room_after h.room e) (by omega)
  have fetch (m : Nat) (hm : m < 3) := code.right.right m hm
  let v₁ := write v 50 ↑(recordAddr n (k+1))
  let v₂ := write v₁ 51 (loopCounter n (k+1))
  have at₈ : p.getD v.pc .stop = .add 50 50 58 := by rw [e.next]; exact fetch 0 (by decide)
  have at₉ : p.getD v₁.pc .stop = .add 51 51 58 := by
    change p.getD (v.pc+1) .stop = _
    rw [e.next]
    exact fetch 1 (by decide)
  have one₂ := (save 58 (by omega) (by decide)).trans h.regs.one
  have h₁ : run p s 9 = v₁ := by
    change step p v = _
    apply inc e.live at₈ (reg 50 (by decide)) (reg 58 (by decide))
      (fits (room_after h.room e) (x := ↑(recordAddr n (k+1))) (by unfold recordAddr; omega))
    rw [one₂, show v.mem 50 = ↑(x+2) from ptr₂]
    unfold x recordAddr
    omega
  have h₂ : run p s 10 = v₂ := by
    rw [run, h₁]
    apply inc (s := v₁) e.live at₉ (reg 51 (by decide)) (reg 58 (by decide))
      (fits (room_after h.room e) (x := loopCounter n (k+1)) (by unfold loopCounter; omega))
    simp [v₁,write,one₂,save 51 (by omega) (by decide),h.ctr,loopCounter]
    omega
  rw [h₂]
  have allE : Effects s v₂ 10 := by
    apply e.trans (b := 2)
    refine ⟨rfl,e.live,?_,rfl,rfl,rfl⟩
    simp only [v₂,v₁,write]
    omega
  have stored (j : Nat) (lo' : 55 ≤ j) : v₂.mem j = v.mem j := by
    simp [v₂,v₁,write, show j ≠ 50 by omega, show j ≠ 51 by omega]
  have saved (j : Nat) (lo' : 55 ≤ j) (hi' : j ≤ 59) : v₂.mem j = s.mem j :=
    (stored j lo').trans (save j (.inr lo') hi')
  refine ⟨allE,allE.live,room_after h.room allE,?_,rfl,rfl,?_⟩
  · exact ⟨(saved 55 (by decide) (by decide)).trans h.regs.offset,
      (saved 56 (by decide) (by decide)).trans h.regs.dst,
      (saved 57 (by decide) (by decide)).trans h.regs.src,
      (saved 58 (by decide) (by decide)).trans h.regs.one,
      (saved 59 (by decide) (by decide)).trans h.regs.counter⟩
  · intro i d hd
    dsimp only
    have low : 64 ≤ recordAddr n i.val + d := by unfold recordAddr; omega
    rw [stored _ (by omega)]
    by_cases now : i.val = k ∧ 0 < d
    · rw [ite_eq_left (by omega : i.val < k+1 ∧ 0 < d), now.1]
      rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl
      · exact new₁
      · exact new₂
    · rw [keep _ (by omega) (by omega) (by unfold x recordAddr; omega)
        (by unfold x recordAddr; omega)]
      simpa only [show (i.val < k+1 ∧ 0 < d) = (i.val < k ∧ 0 < d) by
        apply propext; omega] using h.tape i d hd

private theorem iteration {a s : State} {p : Program} {n β k : Nat}
    (code : Contains p s.pc (normBody s.pc))
    (h : At a s n β k) (more : k < 2^n)
    (fitsA : ∀ i : Index n, FitsData a (a.mem (recordAddr n i.val + 1)) ∧
      FitsData a (a.mem (recordAddr n i.val + 2))) (width : s.width = a.width) :
    let t := run p s 11
    At a t n β (k+1) ∧ t.pc = (if k+1 < 2^n then s.pc else s.pc+11) ∧
    t.elapsed = s.elapsed + 11 * s.width^2 ∧ t.high = s.high ∧ t.width = s.width := by
  let u := run p s 10
  obtain ⟨e,h'⟩ := body code h more fitsA width
  have op : p.getD u.pc .stop = .jumpLE 51 s.pc := by
    rw [show u.pc = s.pc+10 from e.next]
    exact code 10 (by change 10 < 11; decide)
  have reg : FitsAddr u 51 := addr h'.room (by omega)
  let t := {u with pc := if k+1 < 2^n then s.pc else s.pc+11
                   elapsed := u.elapsed + u.width^2}
  have jump : step p u = t := by
    have iffCtr : u.mem 51 ≤ 0 ↔ k+1 < 2^n := by
      rw [show u.mem 51 = loopCounter n (k+1) from h'.ctr]
      unfold loopCounter
      omega
    have pc : u.pc + 1 = s.pc + 11 := by rw [show u.pc = s.pc+10 from e.next]
    simp only [step, show u.halted = false from e.live, Bool.false_eq_true, ↓reduceIte,
      op, execute, touch, Nat.max_eq_left reg.1, Nat.max_eq_left reg.2, pc, iffCtr, t]
  have ht : run p s 11 = t := jump
  rw [ht]
  refine ⟨⟨h'.live, ⟨h'.room.high,h'.room.addressBits,h'.room.dataBits⟩,
    ⟨h'.regs.offset,h'.regs.dst,h'.regs.src,h'.regs.one,h'.regs.counter⟩,
      h'.ptr,h'.ctr,h'.tape⟩, rfl, ?_, e.high, e.width⟩
  change u.elapsed + u.width^2 = _
  rw [show u.elapsed = s.elapsed + 10 * s.width^2 from e.time, show u.width = s.width from e.width]
  omega

private theorem loop {a s : State} {p : Program} {n β : Nat}
    (code : Contains p s.pc (normBody s.pc))
    (h : At a s n β 0)
    (fitsA : ∀ i : Index n, FitsData a (a.mem (recordAddr n i.val + 1)) ∧
      FitsData a (a.mem (recordAddr n i.val + 2))) (width : s.width = a.width)
    (k : Nat) (bound : k ≤ 2^n) :
    let t := run p s (11*k)
    At a t n β k ∧ t.pc = (if k < 2^n then s.pc else s.pc+11) ∧
    t.elapsed = s.elapsed + 11*k * s.width^2 ∧ t.high = s.high ∧ t.width = s.width := by
  induction k with
  | zero =>
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    simpa [pos, run] using h
  | succ k ih =>
    have more : k < 2^n := bound
    obtain ⟨prev, pc, time, high, w⟩ := ih (by omega)
    rw [ite_eq_left more] at pc
    have atLoop : Contains p (run p s (11*k)).pc (normBody (run p s (11*k)).pc) := by
      rw [pc]
      exact code
    obtain ⟨done, pc', time', high', w'⟩ := iteration atLoop prev more fitsA (w.trans width)
    rw [Nat.mul_succ, run_append_steps]
    refine ⟨done, ?_, ?_, high'.trans high, w'.trans w⟩
    · rw [pc] at pc'
      exact pc'
    · rw [time,w] at time'
      rw [Nat.add_mul, ← Nat.add_assoc]
      exact time'

end Norm

/-- A full in-place pass. Two instructions copy the pointer and counter.
Each iteration charges eleven instructions, including the back edge.
No positive-count assumption is needed for converting a word to a bit. -/
theorem normalize_correct {s : State} {p : Program} {n β : Nat}
    (code : Contains p s.pc (normalize s.pc)) (live : s.halted = false)
    (room : OutputRoom s n β) (regs : OutputRegisters s n β 0 0)
    (h : ∀ i : Index n, FitsData s (s.mem (recordAddr n i.val + 1)) ∧
      FitsData s (s.mem (recordAddr n i.val + 2))) :
    let t := run p s (normalizeSteps n)
    t.pc = s.pc + (normalize s.pc).length ∧ t.halted = false ∧
    t.high = s.high ∧ t.width = s.width ∧
    t.elapsed = s.elapsed + normalizeSteps n * s.width ^ 2 ∧ OutputRegisters t n β 0 0 ∧
    ∀ i : Index n, t.mem (recordAddr n i.val) = s.mem (recordAddr n i.val) ∧
      t.mem (recordAddr n i.val + 1) = (if s.mem (recordAddr n i.val + 1) = 0 then 0 else 1) ∧
      t.mem (recordAddr n i.val + 2) = (if s.mem (recordAddr n i.val + 2) = 0 then 0 else 1) := by
  unfold normalize at code
  obtain ⟨e,start⟩ := Norm.init code.left live room regs
  have body : Contains p (run p s 2).pc (normBody (run p s 2).pc) := by
    rw [e.next]
    exact code.right
  obtain ⟨done, pc, time, high, width⟩ := Norm.loop body start h e.width (2^n) (Nat.le_refl _)
  rw [normalizeSteps, run_append_steps]
  refine ⟨?_,done.live,high.trans e.high,width.trans e.width,?_,done.regs,?_⟩
  · rw [ite_eq_right (by omega : ¬ (2^n < (2^n : Nat))), e.next] at pc
    exact pc
  · rw [e.time,e.width] at time
    rw [Nat.add_mul, ← Nat.add_assoc]
    exact time
  · intro i
    refine ⟨?_,?_,?_⟩
    · simpa using done.tape i 0 (by decide)
    · simpa only [i.isLt,true_and,show (0 : Nat) < 1 by decide,↓reduceIte,Norm.bit] using
        done.tape i 1 (by decide)
    · simpa only [i.isLt,true_and,show (0 : Nat) < 2 by decide,↓reduceIte,Norm.bit] using
        done.tape i 2 (by decide)

-- The first record has both flags. The second has only its one flag.
#guard
  let s : State := {
    mem := fun i => match i with
      | 55 => 8 | 56 => 6 | 57 => 70 | 58 => 1 | 59 => -1
      | 70 => 2 | 71 => 3 | 72 => 5 | 73 => 4 | 75 => 7 | _ => 0
    pc := 1, high := 76, width := 11, elapsed := 0, halted := false }
  let t := run ([.stop] ++ normalize 1) s (normalizeSteps 1)
  t.pc == 14 && !t.halted && t.elapsed == 2904 &&
    t.mem 70 == 2 && t.mem 71 == 1 && t.mem 72 == 1 &&
    t.mem 73 == 4 && t.mem 74 == 0 && t.mem 75 == 1

end MSSC.RAM
