import DualColoring.BoundedWordRAM

/-!
# Word RAM without a logarithm instruction

The optional implementation below replaces each logarithm gate by a
two-register loop. Each transition tests the dividend and either returns
the counter or performs one division by two and one increment. The
observation time includes the last test. The arguments to the transition
are words, including on the zero input and at widths zero and one.
-/

namespace DualColoring.Uniform.Bounded.Word

variable {w : Nat}

structure LogRegs (w : Nat) where
  x : Word w
  count : Word w

def logStep (r : LogRegs w) : LogRegs w ⊕ Word w :=
  if r.x ≤ ofNat w 1 then .inr r.count
  else .inl ⟨quot r.x (ofNat w 2), r.count + 1⟩

inductive LogTrace : LogRegs w → Word w → Nat → Prop where
  | stop {r : LogRegs w} {z : Word w}
      (e : logStep r = .inr z) : LogTrace r z 1
  | more {r q : LogRegs w} {z : Word w} {j : Nat}
      (e : logStep r = .inl q) (h : LogTrace q z j) : LogTrace r z (j+1)

private theorem log_half {x : Nat} (hx : 2 ≤ x) : x.log2 = (x/2).log2 + 1 := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (by omega)).mpr
    have := Nat.lt_log2_self (n := x/2)
    rw [Nat.pow_succ]
    omega
  · apply (Nat.le_log2 (by omega)).mpr
    have := Nat.log2_self_le (n := x/2) (by omega)
    rw [Nat.pow_succ]
    omega

private theorem log_trace_aux (r : LogRegs w) (z : Word w)
    (h : r.count.val + r.x.val.log2 = z.val) :
    LogTrace r z (r.x.val.log2+1) := by
  generalize e : r.x.val.log2 = j at *
  induction j generalizing r with
  | zero =>
    have small : r.x.val < 2 := by
      have := Nat.lt_log2_self (n := r.x.val)
      rw [e] at this
      exact this
    have le : r.x ≤ ofNat w 1 := by
      rw [Fin.le_def,ofNat_val]
      omega
    exact .stop (by rw [logStep,if_pos le,show r.count = z from Fin.ext h])
  | succ j ih =>
    have two : 2 ≤ r.x.val := by
      apply Nat.le_of_not_lt
      intro bad
      have : r.x.val = 0 ∨ r.x.val = 1 := by omega
      rcases this with eq | eq <;> rw [eq] at e <;> contradiction
    have gt : ¬ r.x ≤ ofNat w 1 := by rw [Fin.le_def,ofNat_val]; omega
    have hw : 0 < w := by
      cases w with
      | zero => have u : r.x.val < 1 := r.x.isLt; omega
      | succ => omega
    have hq : (quot r.x (ofNat w 2)).val = r.x.val / 2 := by
      rw [quot_val,ofNat_val_of_le _ _ (by omega)]
    have hc : (r.count + 1).val = r.count.val+1 := by
      rw [Fin.val_add,one_val hw,Nat.mod_eq_of_lt (by omega)]
    have he : (quot r.x (ofNat w 2)).val.log2 = j := by
      rw [hq]
      exact Nat.succ.inj ((log_half two).symm.trans e)
    refine .more (by rw [logStep,if_neg gt]) (ih _ he ?_)
    change (r.count + 1).val + j = _
    rw [hc]
    omega

/-- The counter never wraps and the loop takes at most w+1 steps.
The proof counts exactly one final test if the dividend is zero. -/
theorem log_trace (x : Word w) :
    LogTrace ⟨x,0⟩ (log x) (x.val.log2+1) ∧ x.val.log2+1 ≤ w+1 := by
  refine ⟨log_trace_aux _ _ (by simp), Nat.succ_le_succ ?_⟩
  by_cases h : x.val = 0
  · simp [h]
  · exact Nat.le_of_lt ((Nat.log2_lt h).mpr x.isLt)

end DualColoring.Uniform.Bounded.Word

namespace DualColoring.Uniform.Bounded.VM.Scalar.NoLog
open Heap (Handle)
open Expanded (Block)

variable {w : Nat}

/-- While the two registers are live, the original memory and return
label stay fixed. No extra stack frame is pushed by a division. -/
inductive Phase (w : Nat) : Type 1 where
  | run (p : Block w)
  | divide (S : Memory w) (f : Memory w × Handle w → Block w) (r : Word.LogRegs w)

def divide (S : Memory w) (f : Memory w × Handle w → Block w)
    (r : Word.LogRegs w) : Phase w :=
  match Word.logStep r with
  | .inl q => .divide S f q
  | .inr z => .run (f (S,.num z))

/-- Intercept precisely the log opcode before evaluating the gate.
All other gates and the dispatch table are unchanged. -/
def next (n k : Word w) : Phase w → Phase w
  | .run (.done s) => .run (Expanded.dispatch n k s)
  | .run (.issue (.scalar S x _ _ .log) f) => divide S f ⟨x.n,0⟩
  | .run (.issue g f) => .run (f g.run)
  | .divide S f r => divide S f r

def execute (n k : Word w) : Nat → Phase w → Phase w
  | 0, s => s
  | j+1, s => execute n k j (next n k s)

private theorem execute_add (n k : Word w) (i j : Nat) (s : Phase w) :
    execute n k (i+j) s = execute n k j (execute n k i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add,execute]
  | succ i ih => rw [Nat.succ_add,execute,execute,ih]

private theorem log_steps (n k : Word w) (S : Memory w)
    (f : Memory w × Handle w → Block w) {r : Word.LogRegs w} {z : Word w} {j : Nat}
    (trace : Word.LogTrace r z j) (s : Phase w) (start : next n k s = divide S f r) :
    execute n k j s = .run (f (S,.num z)) := by
  induction trace generalizing s with
  | stop e => rw [execute,start,divide,e]; rfl
  | more e _ ih =>
    rw [execute,start,divide,e]
    exact ih _ rfl

theorem one_step (n k : Word w) (p : Block w) :
    ∃ i, i ≤ w+1 ∧ execute n k i (.run p) = .run (Expanded.next n k p) := by
  cases p with
  | done => exact ⟨1,by omega,rfl⟩
  | issue g f =>
    cases g with
    | scalar S x y z o =>
      cases o with
      | log =>
        obtain ⟨trace,bound⟩ := Word.log_trace x.n
        exact ⟨_,bound,log_steps n k S f trace (.run (.issue (.scalar S x y z .log) f)) rfl⟩
      | _ => exact ⟨1,by omega,rfl⟩
    | _ => exact ⟨1,by omega,rfl⟩

theorem simulate (n k : Word w) (j : Nat) (p : Block w) :
    ∃ i, i ≤ (w+1)*j ∧ execute n k i (.run p) = .run (Expanded.execute n k j p) := by
  induction j generalizing p with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ j ih =>
    obtain ⟨a,ha,ea⟩ := one_step n k p
    obtain ⟨b,hb,eb⟩ := ih (Expanded.next n k p)
    refine ⟨a+b,?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · rw [execute_add,ea,eb,Expanded.execute]

theorem finish {n k : Word w} {j : Nat} {S : Memory w} {y : Handle w} {p : Block w}
    (h : Expanded.execute n k j p = .done (.ret S y [])) :
    execute n k ((w+1)*j) (.run p) = .run (.done (.ret S y [])) := by
  obtain ⟨i,le,eq⟩ := simulate n k j p
  rw [h] at eq
  obtain ⟨extra,he⟩ := Nat.exists_eq_add_of_le le
  rw [he,execute_add,eq]
  clear he
  induction extra with
  | zero => rfl
  | succ _ ih => exact ih

end DualColoring.Uniform.Bounded.VM.Scalar.NoLog

namespace DualColoring.Uniform.Bounded
open VM.Scalar (Memory)
open VM.Scalar.NoLog (Phase)
open VM.Scalar.Expanded (overhead)

private theorem width_succ_le (d : Nat) {n k : Nat} (hk : k ≤ n) :
    Word.width d n k + 1 ≤ (n+2)^(d+2) := by
  have hl : (n+2).log2 + 1 ≤ n+2 :=
    (Nat.log2_lt (by omega : n+2 ≠ 0)).mpr Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul_left d hl
  have hd : d+1 ≤ (n+2)^(d+1) := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.pow_succ]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (n+2) hd)
  rw [Nat.succ_mul]
  unfold Word.width
  omega

/-- The factor for all divisions and final tests is absorbed into a
single polynomial. The exponential part of the bound stays exactly 2^k. -/
theorem log_budget {c : Code true} {d n k : Nat} (hd : VM.staticBound c ≤ d)
    (hk : k ≤ n) :
    (Word.width d n k + 1) * (time d n k * overhead c) ≤ time (3*d+5) n k := by
  have ho : overhead c ≤ (n+2)^(d+3) := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) _)
    have h : d+2 < 2^(d+2) := Nat.lt_two_pow_self
    unfold overhead
    rw [Nat.pow_succ]
    omega
  refine Nat.le_trans (Nat.mul_le_mul (width_succ_le d hk) (Nat.mul_le_mul_left _ ho)) ?_
  unfold time
  rw [Nat.mul_right_comm ((n+2)^d),← Nat.pow_add,← Nat.mul_assoc,← Nat.pow_add,
      show d + 2 + (d + (d+3)) = 3*d+5 by omega]
  exact Nat.le_refl _

def trialNoLog (c : Code true) (d n k : Nat) (a : Array Bool) (xs : Vec) :
    Phase (Word.width d n k) :=
  let w := Word.width d n k
  VM.Scalar.NoLog.execute (Word.ofNat w n) (Word.ofNat w k)
    ((w+1) * (time d n k * overhead c)) (.run (.done (initial c w n k a xs)))

def bitNoLog (c : Code true) (d n k : Nat) (G : Graph) (xs : List Nat) : Bool :=
  match trialNoLog c d n k (matrix n G) xs.toArray with
  | .run (.done (.ret _ (.num z) [])) => z.val != 0
  | _ => false

theorem Stops.noLog {c : Code true} {d n k : Nat} {a : Array Bool} {xs : Vec}
    (h : Stops c d n k a xs) :
    ∃ (M : Memory (Word.width d n k)) (z : Word (Word.width d n k)),
      trialNoLog c d n k a xs = .run (.done (.ret M (.num z) [])) ∧
      z.val = (solve n k a xs).val.toNat := by
  obtain ⟨M,z,e,hz⟩ := h
  unfold trial initial at e
  simp only [VM.Scalar.drive_eq] at e
  exact ⟨M,z,VM.Scalar.NoLog.finish (VM.Scalar.Expanded.finish e),hz⟩

/-- One program works at every dimension when the arithmetic instruction
set omits log2. The proof counts the expanded dispatches, word gates and
division steps, and verifies the bit observed on this execution. -/
theorem uniform_word_ram_no_log :
    ∃ (c : Code true) (d : Nat), VM.staticBound c ≤ d ∧
      ∀ n k : Nat, k ≤ n →
        (Word.width d n k + 1) * (time d n k * overhead c) ≤ time (3*d+5) n k ∧
        (∀ (a : Array Bool) (xs : Vec), a.size = n*n → xs.size = n*n →
          (∀ x ∈ xs, x ≤ (128*(n+1))^2) →
          ∃ (M : Memory (Word.width d n k)) (z : Word (Word.width d n k)),
            trialNoLog c d n k a xs = .run (.done (.ret M (.num z) [])) ∧
            z.val = (solve n k a xs).val.toNat) ∧
        RAM.Correct (List.range (generate n).1.tab.q) (List.range n) k
          (checked n (bitNoLog c d n k)) := by
  obtain ⟨c,d,hd,cert⟩ := uniform_word_ram
  refine ⟨c,d,hd,fun n k hk => ?_⟩
  obtain ⟨_,_,_,good⟩ := cert n
  have run := (good k hk).2.2.1
  refine ⟨log_budget hd hk,fun a xs ha hs hx => (run a xs ha hs hx).noLog,?_⟩
  apply correct_checked hk
  intro G xs len valid
  obtain ⟨M,z,e,hz⟩ := (run (matrix n G) xs.toArray (matrix_size n G)
    (by simpa only [List.size_toArray]) (by simpa using valid)).noLog
  unfold bitNoLog answer
  rw [e]
  show (z.val != 0) = _
  rw [hz]
  cases (solve n k (matrix n G) xs.toArray).val <;> rfl

end DualColoring.Uniform.Bounded
