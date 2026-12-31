import MSSC.PackEventWorker
import MSSC.PackEventCorrection

/-! The tag program supplies the bound on the number of pairs
that will be visited by the full signed correction. -/
namespace MSSC.Edition2.Dense.Trial
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {v : I → Pattern p} {t : I → Trial} {dest H : I → Nat} {w : Binary.Zone}

def tagged (t : Trial) (z : Nat) : Trial := t.retag (Tags.unpack (bits t.cs) z)

theorem Input.tagged {n C z : I → Nat} (h : Input S n C t) (code : Reads S z) :
    Input S n C (fun i => (t i).tagged (z i)) :=
  h.retag (read_unpack h.cs.bits_read h.cs.short code h.size h.cap)

def Cheap (v : Pattern p) (t : Trial) :=
  (↑(2^Tags.gain t.cs:Nat):Int) *
    v.sweep (Rectangle.totalHits (v:=v) t true (bits t.cs) 0) ≤ v.sweep (fun _ _ _ => 1)

theorem Counter.program (h : Input S (fun i => (v i).n) (fun i => (v i).cellCount) t)
    (format : p.Format) (sound : ∀ i, (v i).Sound)
    (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (low : ∀ i, S.h i + (v i).scanSpace ≤ dest i) (room : ∀ i, dest i < H i)
    (counter : Counter S v w t) :
    ∃ z : I → Nat, Scratch S H (fun i => ↑(z i))
      (fun i => (v i).scanCost w (t i).cs.length) ∧
      ∀ i, z i < (volume (t i).cs)^((v i).n) ∧ Cheap (v i) ((t i).tagged (z i)) := by
  have run : Tags.Reuse.Worker S (fun i => bits (t i).cs) (fun i => (v i).n) H
      (fun i => (v i).scanCost w (t i).cs.length)
      (fun i => (t i).events (v i)) (fun i => offsets (t i).cs) :=
    counter.worker h format sound base addr reg zero low room
  have sp (i : I) : S.h i < H i :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) (low i)) (room i)
  obtain ⟨z,write,le⟩ := Tags.Reuse.tag_program
    (xs:=fun i => (t i).events (v i)) (T:=fun i => (v i).scanCost w (t i).cs.length)
    base sp h.cs h.size h.cap @run
    (fun i => events_last (v i) (t i))
  refine ⟨z,write,fun i => ⟨(le i).1,?_⟩⟩
  rw [Cheap,sweep_hits _ _ format (sound i),← Int.natCast_mul]
  exact Int.le_trans (Int.ofNat_le.mpr (le i).2) (sweep_bound (v i) (t i))

end MSSC.Edition2.Dense.Trial

#print axioms MSSC.Edition2.Dense.Trial.Counter.program
#print axioms MSSC.Edition2.Dense.Trial.sweep_correction
