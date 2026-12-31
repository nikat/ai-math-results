import MSSC.FloorFilterDecode

/-! The RAM scans the entire square without constructing the prime
subfamily. At the end it restores the actual pair in registers 60 and 59. -/

namespace MSSC.FloorFilter
open MSSC.RAM.Flow

def scanCmd (c : Cmd) : Cmd :=
  .seq (Exact.scanCmd (.seq (decodeCmd 51) c)) (decodeCmd 52)

def scanCost (U T : Nat) := U*U*(4+T+15)+10

structure Winner (B l : Nat) (xs : List Select.Event) (f : Select.Choice → Option Nat)
    (A : Nat → Prop) (s t : Mem) (W : Nat) : Prop where
  result : ∃ b v, Inside (upper B (radix l)) b ∧
    t 60 = b.1 ∧ t 59 = b.2 ∧ t 53 = ↑(v : Nat) ∧ Data W (v : Int) ∧
    f b = some v ∧ 8 * (2^l * Select.score (radix l) xs b) ≤ 6 * Select.total xs
  zero : t 2 = 0
  one : t 3 = 1
  saved : Exact.Frame (frame A) s t

theorem scan_eval {B l H W T : Nat} {m : Mem} {c : Cmd} {A : Nat → Prop}
    {xs : List Select.Event} {f : Select.Choice → Option Nat}
    (hb : 0 < B) (valid : ∀ u ∈ xs, Select.Small B u)
    (scores : Scores B l xs f)
    (worker : Worker c f (upper B (radix l)) H W T A m)
    (reg : Addr H W 60) (fits : Data W ((upper B (radix l) * upper B (radix l) : Nat) : Int))
    (bound : m 58 = upper B (radix l))
    (count : m 50 = ↑(upper B (radix l) * upper B (radix l) : Nat)) :
    ∃ t k, k ≤ scanCost (upper B (radix l)) T ∧ Eval H W (scanCmd c) m t k ∧
      Winner B l xs f A m t W := by
  let U := upper B (radix l)
  have work := asScorer worker reg fits bound
  obtain ⟨v,k,cost,run,idx,out,data,save,z,o,_⟩ :=
    Exact.scan_eval work (reg.down (by decide)) fits count
  obtain ⟨i,y,win,box,ok,cap⟩ := search_spec B l hb xs valid f scores
  unfold search at win
  rw [win] at idx out data
  obtain ⟨⟨pos,hi⟩,_⟩ := ExactFilter.scan_mem win
  have size := (save 58 ⟨.inr rfl,by decide,by decide⟩
    (by decide) (by decide) (by decide)).trans bound
  have entry : v 52 = (i : Int) := idx
  obtain ⟨t,ev,a,q,keep⟩ := decode_eval reg fits o size entry (by decide) pos hi
  have frame' : Exact.Frame (frame A) m t := by
    intro j h x y p
    exact (keep _ h.2.1 h.2.2).trans (save j h x y p)
  refine ⟨t,k+4,?_,run.seq ev,⟨⟨decode U i,y,box,q,a,?_,data,ok,cap⟩,?_,?_,frame'⟩⟩
  · unfold scanCost
    omega
  · exact (keep _ (by decide) (by decide)).trans out
  · exact (keep _ (by decide) (by decide)).trans z
  · exact (keep _ (by decide) (by decide)).trans o

end MSSC.FloorFilter
