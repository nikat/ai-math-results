import DualColoring.BoundedImage
import DualColoring.BoundedSampler

/-!
# Combined word-RAM bound

The deterministic preliminary program computes the number of bits in
one sample. The decision program receives n² independent samples. The
same polynomial envelope covers both instruction counts and the size of
the random input in bits. Neither computation needs a log instruction.
-/
namespace DualColoring.Uniform.Bounded
open VM.Scalar (Memory)
open VM.Scalar.Controller (Image)
open VM.Scalar.Expanded (overhead)

def steps (c : Code true) (d n k : Nat) :=
  (Word.width d n k + 1) * (time d n k * overhead c)

def prepare (s : Code false) (e n i : Nat) :=
  let w := Word.width e n 0
  (Image.drive (Word.ofNat w n) 0
    (Image.pack (.up s) ⟨samplerInitial s w n,.ready⟩) i).unpack

def run (c : Code true) (d n k : Nat) (a : Array Bool) (xs : Vec) (i : Nat) :=
  let w := Word.width d n k
  (Image.drive (Word.ofNat w n) (Word.ofNat w k)
    (Image.pack c ⟨initial c w n k a xs,.ready⟩) i).unpack

def readBit (c : Code true) (d n k : Nat) (G : Graph) (xs : List Nat) : Bool :=
  match run c d n k (matrix n G) xs.toArray (steps c d n k) with
  | ⟨.ret _ (.num z) [], .ready⟩ => z.val != 0
  | _ => false

def Ready (s : Code false) (e n b : Nat) : Prop :=
  (∀ i, ControlOK (.up s) (prepare s e n i).core) ∧
  ∃ (M : Memory (Word.width e n 0)) (z : Word (Word.width e n 0)),
    prepare s e n (steps (.up s) e n 0) = ⟨.ret M (.num z) [],.ready⟩ ∧ z.val = b

def Decides (c : Code true) (d n k : Nat) : Prop :=
  ∀ (a : Array Bool) (xs : Vec), a.size = n*n → xs.size = n*n →
    (∀ x ∈ xs, x ≤ (128*(n+1))^2) →
    ∃ (M : Memory (Word.width d n k)) (z : Word (Word.width d n k)),
      run c d n k a xs (steps c d n k) = ⟨.ret M (.num z) [],.ready⟩ ∧
      z.val = (solve n k a xs).val.toNat

private theorem ready {s : Code false} {e n : Nat} (he : VM.staticBound (.up s) ≤ e)
    (h : SamplerRuns s e n) : Ready s e n (sampleWidth s e n) := by
  rw [h.width_eq]
  obtain ⟨_,_,M,z,eq,_,hz⟩ := h
  have hw := VM.staticBound_lt _ he n 0
  refine ⟨?_,M,z,?_,hz⟩
  · intro i
    simp only [prepare,samplerInitial,Image.faithful _ _ _ _ _ hw]
    exact VM.Scalar.Controller.every_step _ _ i _ _ _ hw
  simp only [prepare,samplerInitial,Image.faithful _ _ _ _ _ hw,steps,time,Nat.pow_zero,Nat.mul_one]
  unfold samplerTrial samplerInitial at eq
  exact VM.Scalar.Controller.finish hw eq

private theorem decides {c : Code true} {d n k : Nat} (hd : VM.staticBound c ≤ d)
    (h : Runs c d n k) : Decides c d n k := by
  intro a xs ha hs hx
  obtain ⟨M,z,eq,hz⟩ := h a xs ha hs hx
  unfold trial initial at eq
  have hw := VM.staticBound_lt _ hd n k
  refine ⟨M,z,?_,hz⟩
  simp only [run,initial,Image.faithful _ _ _ _ _ hw]
  exact VM.Scalar.Controller.finish hw eq

def degree (e d : Nat) := max 22 (max (3*e+5) (3*d+5)) + 2

private theorem combine {s : Code false} {c : Code true} {e d n k b : Nat}
    (he : VM.staticBound (.up s) ≤ e) (hd : VM.staticBound c ≤ d)
    (hb : 2^b ≤ (128*(n+1))^2) (hk : k ≤ n) :
    steps (.up s) e n 0 + n*n*b + steps c d n k ≤ time (degree e d) n k := by
  let m := max 22 (max (3*e+5) (3*d+5))
  have up (u l : Nat) (hu : u ≤ m) (hl : l ≤ k) : time u n l ≤ time m n k :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hu) (Nat.pow_le_pow_right (by decide) hl)
  have pre : steps (.up s) e n 0 ≤ time m n k :=
    Nat.le_trans (log_budget he (Nat.zero_le n)) (up _ 0 (by unfold m; omega) (Nat.zero_le _))
  have post : steps c d n k ≤ time m n k :=
    Nat.le_trans (log_budget hd hk) (up _ k (by unfold m; omega) (Nat.le_refl _))
  have bits : n*n*b ≤ time m n k := by
    refine Nat.le_trans ?_ (up 22 0 (by unfold m; omega) (Nat.zero_le _))
    simp only [time,Nat.pow_zero,Nat.mul_one]
    rw [show 22 = 2+20 by decide,Nat.pow_add,Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_trans hb (Heap.input_scalar_bound n)))
  have growth : time m n k * 4 ≤ time (degree e d) n k := by
    change time m n k * 4 ≤ time (m+2) n k
    unfold time
    rw [Nat.pow_add,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2))
  omega

/-- One width bound covers both phases including scalar addresses. -/
def physical (D n k : Nat) := k + D * ((n+2).log2 + 1) + 3

private theorem width_le {d D n k j : Nat} (hd : d ≤ D) (hj : j ≤ k) :
    Word.width d n j + 2 ≤ physical D n k := by
  have h := Nat.mul_le_mul_right ((n+2).log2+1) hd
  unfold Word.width physical
  omega

/-- Uniform randomized Dual Coloring on bounded words. The preliminary
and decision programs and all polynomial exponents are fixed before
the dimensions. The count includes a unit per random input bit. -/
theorem standard_word_ram :
    ∃ (s : Code false) (c : Code true) (e d D : Nat),
      VM.staticBound (.up s) ≤ e ∧ VM.staticBound c ≤ d ∧
      ∀ n : Nat, ∃ b : Nat, Ready s e n b ∧
        128*(n+1) ≤ 2^b ∧ 2^b ≤ (128*(n+1))^2 ∧
      ∀ k : Nat, k ≤ n →
        Word.width e n 0 + 2 ≤ physical D n k ∧
        Word.width d n k + 2 ≤ physical D n k ∧
        b ≤ Word.width d n k ∧
        steps (.up s) e n 0 + n*n*b + steps c d n k ≤ (n+2)^D * 2^k ∧
        (∀ a xs i, ControlOK c (run c d n k a xs i).core) ∧
        Decides c d n k ∧
        RAM.Correct (List.range (2^b)) (List.range n) k (checked n (readBit c d n k)) := by
  obtain ⟨s,e,c,d,he,hd,h⟩ := sampled_uniform_word_ram
  refine ⟨s,c,e,d,degree e d,he,hd,fun n => ?_⟩
  obtain ⟨ok,low,high,hk'⟩ := h n
  refine ⟨_,ready he ok,low,high,fun k hk => ?_⟩
  obtain ⟨fit,_,machine,_⟩ := hk' k hk
  have dec := decides hd machine
  refine ⟨width_le (by unfold degree; omega) (Nat.zero_le _),
    width_le (by unfold degree; omega) (Nat.le_refl _),fit,
    combine he hd high hk,?_,dec,?_⟩
  · intro a xs i
    have hw := VM.staticBound_lt _ hd n k
    simp only [run,initial,Image.faithful _ _ _ _ _ hw]
    exact VM.Scalar.Controller.every_step _ _ i _ _ _ hw
  rw [ok.width_eq,← (Binary.sampleField n).order,← generate_order]
  apply correct_checked hk
  intro G xs len valid
  obtain ⟨M,z,e,hz⟩ := dec (matrix n G) xs.toArray (matrix_size n G)
    (by simpa only [List.size_toArray]) (by simpa using valid)
  unfold readBit answer
  rw [e]
  show (z.val != 0) = _
  rw [hz]
  cases (solve n k (matrix n G) xs.toArray).val <;> rfl

/-- Explicit bit budget, including the empty graph. -/
theorem tape_budget {n b : Nat} (high : 2^b ≤ (128*(n+1))^2) :
    n*n*b ≤ n*n*((7+((n+2).log2+1))*2) := by
  have h : n+2 ≤ 2^((n+2).log2 + 1) := Nat.le_of_lt Nat.lt_log2_self
  have step : 128*(n+1) ≤ 2^(7+((n+2).log2+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left (2^7) (Nat.le_trans (Nat.le_succ (n+1)) h)
  have cap : 2^b ≤ 2^((7+((n+2).log2+1))*2) := by
    rw [Nat.pow_mul]
    exact Nat.le_trans high (Nat.pow_le_pow_left step 2)
  apply Nat.mul_le_mul_left
  apply Nat.le_of_not_lt
  intro bad
  exact (Nat.not_lt_of_ge cap) (Nat.pow_lt_pow_right (by decide : 1 < 2) bad)

/-- The error count refers directly to the bit returned by the word
image on the uniform sample space. No validation routine is charged or
needed on these inputs. -/
theorem word_ram_trial :
    ∃ (s : Code false) (c : Code true) (e d D : Nat),
      VM.staticBound (.up s) ≤ e ∧ VM.staticBound c ≤ d ∧
      ∀ n : Nat, ∃ b : Nat, Ready s e n b ∧
        128*(n+1) ≤ 2^b ∧ 2^b ≤ (128*(n+1))^2 ∧
        n*n*b ≤ n*n*((7+((n+2).log2+1))*2) ∧
      ∀ k : Nat, k ≤ n →
        Word.width e n 0 + 2 ≤ physical D n k ∧
        Word.width d n k + 2 ≤ physical D n k ∧
        b ≤ Word.width d n k ∧
        steps (.up s) e n 0 + n*n*b + steps c d n k ≤ (n+2)^D * 2^k ∧
        (∀ a xs i, ControlOK c (run c d n k a xs i).core) ∧
        Decides c d n k ∧
        OnTapes n k (2^b) (readBit c d n k) := by
  obtain ⟨s,c,e,d,D,he,hd,h⟩ := standard_word_ram
  refine ⟨s,c,e,d,D,he,hd,fun n => ?_⟩
  obtain ⟨b,ready',lo,hi,hk'⟩ := h n
  refine ⟨b,ready',lo,hi,tape_budget hi,fun k hk => ?_⟩
  obtain ⟨ws,wc,fit,budget,control,dec,ok⟩ := hk' k hk
  exact ⟨ws,wc,fit,budget,control,dec,on_tapes hi ok⟩

end DualColoring.Uniform.Bounded
