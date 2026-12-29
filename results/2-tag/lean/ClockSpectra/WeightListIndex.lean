import ClockSpectra.WeightListCover

/-!
The search for a renaming and a ledger index can be run once and its
output supplied as data. Verification still checks the actual tables,
including connectivity, and every lookup in the kernel.
-/
namespace ClockSpectra.WeightList
open Pump Profile

abbrev Index := (Letter × Letter) × Nat
def search (L : Ledger) (t : Triple) : Index :=
  let go := fun ij => L.findIdx fun e => e.1 == raw (NonErase.normalize (table t) ij)
  let ij := (orders.find? fun ij => go ij < L.length).getD (2,1)
  (ij,go ij)

def hints (L : Ledger) (v : Vector) : List Index := (tables v).map (search L)
def matchIndex (L : Ledger) (t : Triple) (h : Index) : Bool :=
  decide (h.1 ∈ orders) && match L[h.2]? with
    | none => false
    | some e => e.1 == raw (NonErase.normalize (table t) h.1)

def matchAll (L : Ledger) : List Triple → List Index → Bool
  | [], [] => true
  | t::ts, h::hs => matchIndex L t h && matchAll L ts hs
  | _,_ => false

def verifiedAt (L : Ledger) (v : Vector) (hs : List Index) : Bool :=
  matchAll L (tables v) hs

variable {L : Ledger}
theorem matchIndex_sound {t : Triple} {h : Index} (e : matchIndex L t h = true) :
    listed L t = true := by
  obtain ⟨hi,he⟩ := Bool.and_eq_true_iff.mp e
  refine List.any_eq_true.mpr ⟨_,of_decide_eq_true hi,List.any_eq_true.mpr ?_⟩
  split at he
  · contradiction
  next el hget => exact ⟨el,List.mem_of_getElem? hget,he⟩

theorem matchAll_sound {ts : List Triple} {hs : List Index} (h : matchAll L ts hs = true) :
    ts.all (listed L) = true := by
  induction ts generalizing hs with
  | nil => rfl
  | cons t ts ih =>
    cases hs with
    | nil => contradiction
    | cons i is =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      rw [List.all_cons,matchIndex_sound ha,ih hb]
      rfl

theorem verifiedAt_sound {v : Vector} {hs : List Index} (h : verifiedAt L v hs = true) :
    coversAt L v = true := matchAll_sound h

theorem combine (a : coversAt L (1,1,2) = true) (b : coversAt L (1,2,2) = true)
    (c : coversAt L (1,2,3) = true) (d : coversAt L (1,2,4) = true)
    (e : coversAt L (2,3,4) = true) : covers L = true := by
  simp [covers,weights,a,b,c,d,e]

end ClockSpectra.WeightList
