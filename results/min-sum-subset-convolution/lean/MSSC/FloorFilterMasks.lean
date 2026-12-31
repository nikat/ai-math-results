import MSSC.FloorFilterTagScan
import MSSC.PackWeight

/-! Position tags on the three actual masks. At a genuine occurrence
they cancel. At a moving occurrence the last changed bit contributes
exactly one positive or negative copy of its tag. -/

namespace MSSC.FloorFilter.Tags
open MSSC.Filter MSSC.Select

open MSSC.Edition2 Packed

def bit (a i : Nat) := a / 2^i % 2
def label (n a : Nat) (g : Table) := nsum (fun i => bit a i * g i) n

/-- Indices are the three masks on the numerical legs. -/
structure Record where
  key : Int
  x : Nat
  y : Nat
  z : Nat

namespace Record
variable (e : Record)

def atWidth (n : Nat) (g : Table) :=
  e.key + label n e.x g + label n e.y g - label n e.z g

def delta (v : Nat) : Int := (bit e.x v : Int) + bit e.y v - bit e.z v

def Pivot (n v : Nat) : Prop :=
  v < n ∧ (e.delta v = 1 ∨ e.delta v = -1) ∧ ∀ i, v < i → i < n → e.delta i = 0

theorem prior (n : Nat) (g f : Table) (h : ∀ i, i < n → g i = f i) :
    e.atWidth n g = e.atWidth n f := by
  have r (a : Nat) : label n a g = label n a f :=
    nsum_congr fun i hi => by rw [h i hi]
  rw [atWidth,atWidth,r,r,r]

def event (v : Nat) : Event :=
  ⟨v,decide (e.delta v = -1),e.atWidth v,e.prior v⟩

theorem advance (g : Table) (i : Nat) :
    e.atWidth (i+1) g = e.atWidth i g + e.delta i * (g i:Int) := by
  simp only [atWidth,label,nsum,delta,Int.natCast_add,Int.natCast_mul,Int.sub_mul,Int.add_mul]
  omega

theorem same_tail (g : Table) {u n : Nat} (le : u ≤ n)
    (h : ∀ i, u ≤ i → i < n → e.delta i = 0) :
    e.atWidth n g = e.atWidth u g := by
  induction n with
  | zero => rw [show u = 0 by omega]
  | succ n ih =>
    by_cases a : u = n+1
    · rw [a]
    rw [advance,h n (by omega) (by omega),Int.zero_mul,Int.add_zero]
    exact ih (by omega) (fun i b c => h _ b (by omega))

theorem genuine (g : Table) (n : Nat) (h : ∀ i, i < n → e.delta i = 0) :
    e.atWidth n g = e.key := by
  rw [same_tail e g (Nat.zero_le n) (fun i _ => h i)]
  simp [atWidth,label,nsum]

theorem moving (g : Table) {n v : Nat} (h : e.Pivot n v) :
    e.atWidth n g = (e.event v).result g := by
  rw [same_tail e g (show v+1 ≤ n from h.1) (fun i hi => h.2.2 i hi),advance]
  rcases h.2.1 with q|q <;> simp [event,Event.result,Event.eval,q] <;> omega

theorem candidate (g : Table) {n v : Nat} (h : e.Pivot n v) (t : Nat) :
    e.atWidth n (put g v t) = (e.event v).eval g t := by
  exact (e.moving _ h).trans ((e.event v).put_eq rfl t)

theorem donor (n E I : Nat) (h : ∀ i, i < n →
    e.delta i = (bit E i:Int) - bit I i) (g : Table) :
    e.atWidth n g = e.key + label n E g - label n I g := by
  induction n with
  | zero => simp [atWidth,label,nsum]
  | succ n ih =>
    rw [advance,h n (by omega),ih (fun i hi => h _ (by omega))]
    simp only [label,nsum,Int.natCast_add,Int.natCast_mul,Int.sub_mul]
    omega

theorem pivot_of_last {n E I v : Nat} (h : ∀ i, i < n →
    e.delta i = (bit E i:Int) - bit I i) (hv : v < n)
    (ne : bit E v ≠ bit I v) (last : ∀ i, v < i → i < n → bit E i = bit I i) :
    e.Pivot n v := by
  refine ⟨hv,?_,?_⟩
  · rw [h _ hv]
    unfold bit at *
    omega
  · intro i a b
    rw [h i b,last i a b,Int.sub_self]

end Record

def record (cs : List Lane) (u v w : Int) (x y z : Nat) : Record :=
  ⟨key cs u v w,x,y,z⟩

theorem exact_record {cs : List Lane} (h : Good cs) (u v w : Int)
    (x y z n : Nat) (g : Table) (e : ∀ i, i < n → bit x i + bit y i = bit z i) :
    residue (volume cs) ((record cs u v w x y z).atWidth n g) ∈ offsets cs ↔
      accept cs u v w := by
  have ok (i : Nat) (hi : i < n) : (record cs u v w x y z).delta i = 0 := by
    simp only [Record.delta,record]
    have := e i hi
    omega
  rw [Record.genuine _ g n ok]
  simp only [record,residue,← Int.natCast_emod,Nat.mod_eq_of_lt (key_lt h u v w),
    Int.toNat_natCast]
  exact offset_iff h u v w

end MSSC.FloorFilter.Tags
