import MSSC.FlowInput
import MSSC.FlowCore
import MSSC.LastRound

/-! Arithmetic invariant for direct refinement of the prefix table.
The two counts report tags among all minimizers at the current level.
Their positive magnitudes may include arbitrary multiplicities. -/
namespace MSSC.RAM.Flow.Refine
variable {n β k : Nat} {f g : Table n}

def pref (β k : Nat) (f : Table n) : Table n := prefixValue (signedDigits β f) k

def bit (β k : Nat) (f : Table n) : Table n := signedDigits β f k

def Tag (β k : Nat) (f g : Table n) (i : Index n) (h b : Int) : Prop :=
  ∃ a, Valid i a ∧ pref β k f a + pref β k g (other i a) = h ∧
    bit β k f a + bit β k g (other i a) = b

def inc (x y : Int) : Int := if 0 < x then 0 else if 0 < y then 1 else 2

theorem bit_bound (β k : Nat) (f : Table n) (i : Index n) : IsDigit (bit β k f i) :=
  digitAtBound (β+1) (f i + 2^β) k

theorem pref_next (β k : Nat) (f : Table n) (i : Index n) :
    pref β (k+1) f i = 2 * pref β k f i + bit β k f i := rfl

theorem pref_bound (β k : Nat) (f : Table n) (i : Index n) :
    0 ≤ pref β k f i ∧ pref β k f i < 2^k := by
  induction k with
  | zero => simp [pref,prefixValue]
  | succ k ih =>
    have d := bit_bound β k f i
    unfold IsDigit at d
    rw [pref_next,Int.pow_succ]
    omega

theorem prefix_zero (β : Nat) (f g : Table n) :
    Convolution (pref β 0 f) (pref β 0 g) (fun _ => 0) := by
  intro i
  obtain ⟨a,ha⟩ := hasCut i
  exact ⟨⟨a,ha,rfl⟩,fun _ _ => Int.le_refl _⟩

theorem refine_one {i : Index n} {h x y : Int} (_hk : k ≤ β)
    (old : MinimumOn (Valid i) (fun a => pref β k f a + pref β k g (other i a)) h)
    (zero : 0 < x ↔ Tag β k f g i h 0) (one : 0 < y ↔ Tag β k f g i h 1) :
    MinimumOn (Valid i) (fun a => pref β (k+1) f a + pref β (k+1) g (other i a))
      (2*h + inc x y) := by
  have eq : inc x y = digitChoice (decide (0 < x)) (decide (0 < y)) := by
    simp [inc,digitChoice]
  rw [eq]
  refine oneBitMinimum (f:=pref β k f) (g:=fun a => pref β k g (other i a))
    (e:=bit β k f) (d:=fun a => bit β k g (other i a)) old
    (fun _ _ => bit_bound ..) (fun _ _ => bit_bound ..) ?_
  apply minimumFromFlags old.1
  · intro a _
    have u := bit_bound β k f a
    have v := bit_bound β k g (other i a)
    unfold IsDigit at u v
    omega
  · simpa only [Reports,decide_eq_true_eq,Tag,and_assoc] using zero
  · simpa only [Reports,decide_eq_true_eq,Tag,and_assoc] using one

theorem pref_last (hf : Bounded β f) : pref β β f = halfTable β f := by
  funext i
  have dec := decodeSigned β f i ⟨Int.le_of_lt (hf i).1,(hf i).2⟩
  change pref β (β+1) f i = f i + 2^β at dec
  rw [pref_next] at dec
  have digit := bit_bound β β f i
  unfold IsDigit at digit
  unfold halfTable
  omega

theorem bit_last (β : Nat) (f : Table n) (i : Index n) :
    bit β β f i = (f i + 2^β) % 2 := by
  simp [bit,signedDigits,inputDigits,digitAt]

theorem tag_last (hf : Bounded β f) (hg : Bounded β g) (i : Index n) (h b : Int) :
    Tag β β f g i h b ↔ HasLastTag β f g i h b := by
  simp only [Tag,pref_last hf,pref_last hg,bit_last,HasLastTag]

end MSSC.RAM.Flow.Refine
