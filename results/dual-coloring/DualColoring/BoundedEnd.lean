import DualColoring.BoundedSimulation
import DualColoring.BoundedHeapAccess
import DualColoring.BoundedControl
import DualColoring.BoundedBudget

/-!
# Uniform Dual Coloring on finite words

The physical memory is a function from (w+2)-bit words to (w+2)-bit
words. Its nonzero input prefix consists of a constant header and two
arrays. A control item is a static label, and the maximum stack depth
is independent of the input. The time index j belongs to the observer.
-/

namespace DualColoring.Uniform.Bounded
open Machine (put)
open VM (staticBound rom)
open VM.Scalar (Memory)

/-- The initial state contains only dimensions, matrix and tape. -/
def initial (c : Code true) (w n k : Nat) (a : Array Bool) (xs : Vec) :
    VM.Scalar.State w :=
  let p := Heap.input w n k a xs
  .enter (VM.Scalar.input p.1) c p.2 []

def trial (c : Code true) (d n k : Nat) (a : Array Bool) (xs : Vec) (j : Nat) :
    VM.Scalar.State (Word.width d n k) :=
  let w := Word.width d n k
  VM.Scalar.drive (Word.ofNat w n) (Word.ofNat w k) j (initial c w n k a xs)

/-- Every live code pointer and saved operand is from a fixed finite ROM.
The continuation stack has a fixed bound, even on a nonhalting prefix. -/
def ControlOK (c : Code true) {w : Nat} (u : VM.Scalar.State w) : Prop :=
  u.view.frames.length ≤ (rom c).length ∧ (rom c).length < 2^w ∧
    ∀ a ∈ u.view.items, a.value < 2^w ∧ ∃ i : Word w, (rom c)[i.val]? = some a

theorem control_trial {c : Code true} {d : Nat} (hd : staticBound c ≤ d)
    (n k : Nat) (a : Array Bool) (xs : Vec) (j : Nat) :
    ControlOK c (trial c d n k a xs j) := by
  have hw := VM.staticBound_lt c hd n k
  unfold ControlOK trial initial
  simp only [VM.Scalar.drive_eq,VM.Scalar.execute_view]
  simp only [VM.Scalar.State.view, VM.Scalar.input_view]
  exact ⟨(VM.control ..).1,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hw,
    (VM.control_words _ _ _ _ _ _ hw).2⟩

/-- The output is a terminal numeric handle containing exactly the answer bit. -/
def Stops (c : Code true) (d n k : Nat) (a : Array Bool) (xs : Vec) : Prop :=
  ∃ (M : Memory (Word.width d n k)) (z : Word (Word.width d n k)),
    trial c d n k a xs (time d n k) = .ret M (.num z) [] ∧
    z.val = (solve n k a xs).val.toNat

def bit (c : Code true) (d n k : Nat) (G : Graph) (xs : List Nat) : Bool :=
  match trial c d n k (matrix n G) xs.toArray (time d n k) with
  | .ret _ (.num z) [] => z.val != 0
  | _ => false

def Runs (c : Code true) (d n k : Nat) : Prop :=
  ∀ (a : Array Bool) (xs : Vec), a.size = n*n → xs.size = n*n →
    (∀ x ∈ xs, x ≤ (128*(n+1))^2) → Stops c d n k a xs

theorem runs_correct {c : Code true} {d n k : Nat} (hk : k ≤ n) (h : Runs c d n k) :
    RAM.Correct (List.range (generate n).1.tab.q) (List.range n) k
      (checked n (bit c d n k)) := by
  apply correct_checked hk
  intro G xs len valid
  obtain ⟨M,z,e,hz⟩ := h (matrix n G) xs.toArray (matrix_size n G)
    (by simpa only [List.size_toArray]) (by simpa using valid)
  unfold bit answer
  rw [e]
  show (z.val != 0) = _
  rw [hz]
  cases (solve n k (matrix n G) xs.toArray).val <;> rfl

theorem run_program {c : Code true} {d n k : Nat} (hk : k ≤ n)
    (hc : ∀ (a : Array Bool) (xs : Vec),
      c.run n k (put ((n,k),(a,xs))) = put (solve n k a xs).val)
    (space : let w := Word.width d n k
             n < 2^w ∧ 2^k < 2^w ∧ VM.Fits (Word.ofNat w n) c ∧
             c.rate n k ≤ time d n k ∧ (n+2)^20 + 2*c.rate n k < 2^w) :
    Runs c d n k := by
  intro a xs ha hs hx
  let w := Word.width d n k
  obtain ⟨hn,hpow,fit,rate,room⟩ := space
  have en : (Word.ofNat w n).val = n := Word.ofNat_val_of_le _ _ (by unfold w; omega)
  have ek : (Word.ofNat w k).val = k := Word.ofNat_val_of_le _ _ (by unfold w; omega)
  obtain ⟨fresh,top,rep⟩ := Heap.input_spec (w := w) hk ha hs hx (by unfold w; omega)
  have h := VM.simulate (Word.ofNat w n) (Word.ofNat w k) c fit (by rw [ek]; exact hpow)
    rep fresh (by rw [en,ek]; unfold w at *; omega) []
  rw [en,ek,hc] at h
  obtain ⟨T,y,st,_,hy⟩ := h
  obtain ⟨M,e,_⟩ := VM.Scalar.drive_ret (st.finish rate)
  change Heap.Rep T y (.num (solve n k a xs).val.toNat) at hy
  generalize eh : (solve n k a xs).val.toNat = v at *
  cases hy with
  | num z => exact ⟨M,z,e,eh.symm⟩

end DualColoring.Uniform.Bounded
