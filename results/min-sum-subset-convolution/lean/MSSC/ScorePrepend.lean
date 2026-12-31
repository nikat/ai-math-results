import MSSC.ScoreReload
import MSSC.ScoreGate

/-! Only an accepted trial asks for the genuine count. At that
point the current map has used register 55 for its own capacity. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

def prepend (c : Cmd) (reader : Nat → Cmd) (j : Nat) (i : Nat) : Cmd :=
  if i = j then .seq reload c else reader i

theorem Reader.restart (job : Reader c true g Q H W T R s) (clean : Quiet R)
    (src : s 49 = d) (cap : s (d-6) = g.cap) (ptr : R 49) (stored : R (d-6))
    (lo : 100 ≤ d) (far : Addr H W d) (fit : Data W (g.cap : Int)) :
    Reader (.seq reload c) false g Q H W (T+3) R s := by
  intro m anc zero one mod _
  obtain ⟨v,ev,val,save⟩ :=
    reload_eval ((anc 49 ptr).trans src) ((anc _ stored).trans cap) lo far fit
  have fr : Frame R m v := by
    intro i hi
    have := quiet_reg clean i hi
    exact save i (by omega) (by omega)
  obtain ⟨t,l,time,run,z,o,cnt,size,same,keep⟩ := job v (anc.after fr)
    ((save 2 (by decide) (by decide)).trans zero) ((save 3 (by decide) (by decide)).trans one)
    ((save 46 (by decide) (by decide)).trans mod) (fun _ => val)
  exact ⟨_,_,by omega,ev.seq run,z,o,cnt,size,
    same.trans (save 54 (by decide) (by decide)),fr.trans keep⟩

theorem Readers.shift (jobs : Readers reader Q H W T R s ps) (c : Cmd) (le : ps.length ≤ j) :
    Readers (prepend c reader j) Q H W (T+3) R s ps := by
  induction ps with
  | nil => trivial
  | cons P ps ih =>
    rw [List.length_cons] at le
    refine ⟨?_,ih jobs.2 (by omega)⟩
    rw [prepend,ite_eq_right (by omega : ps.length ≠ j)]
    intro m entry z o mod cap
    obtain ⟨t,l,time,ev,out⟩ := jobs.1 m entry z o mod cap
    exact ⟨_,_,by omega,ev,out⟩

theorem insert (job : Reader (.seq reload c) false g Q H W (T+3) R s)
    (jobs : Readers reader Q H W T R s ps) :
    Readers (prepend c reader ps.length) Q H W (T+3) R s (g::ps) := by
  refine ⟨?_,jobs.shift c (Nat.le_refl _)⟩
  rw [prepend,ite_eq_left rfl]
  exact job

end MSSC.RAM.Flow.ScoreK
