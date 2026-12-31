import MSSC.FloorFilterSetup

/-! The outer code of a numerical trial search. It reads B and the radix,
discovers the range of trials, calls a supplied scoring procedure and
returns the winning modulus and multiplier. -/

namespace MSSC.FloorFilter
open MSSC.RAM.Flow

variable {B l H W T : Nat} {m : Mem} {A : Nat → Prop}

def searchCmd (c : Cmd) := Cmd.seq setupCmd (scanCmd c)

def searchCost (B p T : Nat) := setupCost B p + scanCost (upper B p) T

def Preserved (A : Nat → Prop) (s t : Mem) :=
  ∀ i, A i → i < 50 ∨ i = 56 ∨ i = 57 ∨ 63 < i → t i = s i

/-- The scorer may read the input cells, B, the radix and U, and use the
two trial registers as well as its own scratch memory. Only its contract
is needed. In particular there is no prime generation or oracle call in
the search code itself. -/
theorem search_eval {c : Cmd} {xs : List Select.Event} {f : Select.Choice → Option Nat}
    (hb : 0 < B) (valid : ∀ u ∈ xs, Select.Small B u)
    (scores : Scores B l xs f)
    (zero : m 2 = 0) (one : m 3 = 1) (inB : m 56 = B) (inp : m 57 = radix l)
    (reg : Addr H W 63)
    (fits : Data W ((upper B (radix l) * upper B (radix l) : Nat) : Int))
    (worker : ∀ v, v 58 = (upper B (radix l) : Int) → Preserved A m v →
      Worker c f (upper B (radix l)) H W T A v) :
    ∃ t k, k ≤ searchCost B (radix l) T ∧ Eval H W (searchCmd c) m t k ∧
      Preserved A m t ∧ t 2 = 0 ∧ t 3 = 1 ∧
      ∃ b v, Inside (upper B (radix l)) b ∧ t 60 = b.1 ∧ t 59 = b.2 ∧
        t 53 = ↑(v : Nat) ∧ Data W (v : Int) ∧ f b = some v ∧
        8*(2^l * Select.score (radix l) xs b) ≤ 6 * Select.total xs := by
  obtain ⟨s,start,size,bound,keep⟩ := setup_eval zero one inB inp (positive l) reg fits
  have frame₀ : Preserved A m s := fun j _ hj => keep j (by omega) (by omega)
  obtain ⟨t,k,cost,run,out⟩ := scan_eval hb valid scores (worker s size frame₀)
    (reg.down (by decide)) fits size bound
  refine ⟨t,_,Nat.add_le_add_left cost _,start.seq run,?_,out.zero,out.one,out.result⟩
  intro i hi h
  by_cases a : i = 2
  · subst i
    exact out.zero.trans zero.symm
  by_cases b : i = 3
  · subst i
    exact out.one.trans one.symm
  exact (out.saved _ ⟨.inl hi,by omega,by omega⟩ a b (by omega)).trans (frame₀ i hi h)

/-- The search range is polynomial in B times a power of two linear
in the coordinate length. -/
theorem range_bound (B l : Nat) :
    upper B (radix l) ≤ (64 * (B+1) * (B+l+5)) * 2^(l+3) := by
  have r : radix l = 2^(l+3) := by rw [radix,Nat.pow_add,Nat.mul_comm]
  have eq : B*radix l+radix l = (B+1)*2^(l+3) := by rw [Nat.succ_mul,r]
  have lt : B*radix l+radix l < 2^(B+l+4) := by
    rw [eq,show B+l+4 = B+1+(l+3) by omega,Nat.pow_add 2 (B+1) (l+3)]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  apply Nat.le_trans (ExactFilter.limit_le lt)
  rw [eq,←Nat.mul_assoc,Nat.mul_right_comm]
  exact Nat.le_refl _

end MSSC.FloorFilter
