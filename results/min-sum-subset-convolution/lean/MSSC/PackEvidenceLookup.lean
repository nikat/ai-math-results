import MSSC.PackEvidenceTables
import MSSC.PackTapeFinish

/-! A table lookup reads a signed count at the location dictated
by the output role. Its bit width is inherited from the increment. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering

variable {g : Nat} {I : Type} {S : Scope I} {q : I → Tape g}
    {reserve : Nat → Nat} {out : Tape g → Mem}

def schedule (b : Nat) (h : b < 2) : List Job :=
  orders.map fun r => ⟨r,b,h⟩

def tasks := schedule 0 (by decide) ++ schedule 1 (by decide)

theorem task_mem (b : Nat) (h : b < 2) (r : Roles) (hr : r ∈ orders) :
    (⟨r,b,h⟩ : Job) ∈ tasks := by
  have mem : (⟨r,b,h⟩ : Job) ∈ schedule b h := List.mem_map.mpr ⟨r,hr,rfl⟩
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ mem

def startAt (reserve : Nat → Nat) (x : Tape g) := x.base 0 + reserve x.n
def endAt (reserve : Nat → Nat) (x : Tape g) := startAt reserve x + tasks.length*2^x.n

def ReadSize (reserve : Nat → Nat) : Prop :=
  ∀ {I : Type} {S : Scope I} {n : I → Nat}, Reads S n → Poly S.n n →
    Reads S (fun i => reserve (n i))

theorem read_start (h : Live S q) (r : ReadSize reserve) :
    Reads S (fun i => startAt reserve (q i)) := (h.base 0).add (r h.dim h.nSize)

theorem Tables.lookup
    (tables : Tables id Tape.size (startAt (g:=g) reserve) out tasks)
    (r : ReadSize reserve) (h : Live S q)
    (high : ∀ i, S.h i = endAt reserve (q i))
    (same : ∀ i j, (q i).base 0 ≤ j → S.data i j = out (q i) j)
    {a : Job} (mem : a ∈ tasks) {z : ∀ i, Index (q i).n}
    (idx : Reads S (fun i => (z i).val)) :
    ∃ v, Read S v ∧ ∀ i, 0 < v i ↔ collects (q i) a (slot a.role (z i)).val := by
  obtain ⟨k,lt,f,⟨b,poly,bound⟩,get,pos⟩ := tables a mem
  let j := fun i => (slot a.role (z i)).val
  let p := fun i => startAt reserve (q i) + k*2^(q i).n + j i
  have addr : Reads S p := ((read_start h r).add ((Reads.const _ k).mul h.count)).add
    (read_slot a.role h (z:=z) idx)
  have room (i : I) : p i < S.h i := by
    have le := Nat.mul_le_mul_right (2^(q i).n) lt
    rw [Nat.succ_mul] at le
    have good : j i < 2^(q i).n := (slot a.role (z i)).isLt
    rw [high,endAt]
    unfold p
    omega
  have val (i : I) : S.data i (p i) = f (q i) (j i) := by
    rw [same]
    · exact get _ _ (slot a.role (z i)).isLt
    · unfold p startAt
      omega
  have small : Poly S.n (fun i => b (q i)) := by
    obtain ⟨u,cap⟩ := poly
    exact ⟨u,fun i => by rw [h.size];exact cap _⟩
  have len : Short S.n (fun i => S.data i (p i)) := by
    apply short_of_power small
    intro i
    rw [val]
    exact bound _ _
  exact ⟨_,(addr.load room len).congr val,fun i => pos _ _⟩

end MSSC.Edition2.Evidence
