import ClockSpectra.PhysicalList
import ClockSpectra.LiftList
import ClockSpectra.Stationary
import ClockSpectra.PairPump
import ClockSpectra.PositiveIdentity
import ClockSpectra.WeightListCover

/-! The 238 connected representatives of unequal weight. -/
namespace ClockSpectra.Decision
open Profile Pump
/-- With the block P(B), one copy produces two and two copies produce a reset. -/
def pairs : List (Triple × List Bool × Nat) := [
  (([1],[0,2],[0,1,0,1]),[true,true],4),
  (([1],[0,2],[1,0,1,0]),[true,false],4),
  (([1],[2,0],[0,1,0,1]),[false,true],4),
  (([1],[2,0],[1,0,1,0]),[false,false],4),
  (([1],[0,2],[0,0,0,0,0,0]),[true,false,false],3),
  (([1],[2,0],[0,0,0,0,0,0]),[false,false,false],3),
  (([1],[0,2],[1,1,1]),[true,false],3),
  (([1],[2,0],[1,1,1]),[false,false],3)]

def checkPair (t : Triple × List Bool × Nat) :=
  pairTest (table t.1) t.1.2.1 t.2.1 2 t.2.2

theorem pairOK : pairs.all checkPair = true := by decide +kernel

def ledger : WeightList.Ledger :=
  parityCases.map (fun t => (t,.I)) ++
  growth.map (fun p => (p.1,.I)) ++
  pairs.map (fun p => (p.1,.I)) ++
  Lift.liftCases.map (fun p => (p.rules,.I)) ++
  Stationary.certificates.map (fun p => (p.1,.I)) ++
  positiveCases.map (fun p => (p.rules,p.label)) ++
  [(Exceptional.triple,.II),(raw (back Exceptional.T),.II)]

theorem ledger_size : ledger.length = 238 := by decide +kernel
theorem exceptional : HasClass Exceptional.T .II :=
  Exceptional.positive_class

theorem ledger_sound {t c} (hm : (t,c) ∈ ledger) : HasClass (table t) c := by
  simp only [ledger,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with (((((⟨p,hp,e⟩|⟨p,hp,e⟩)|⟨p,hp,e⟩)|⟨p,hp,e⟩)|⟨p,hp,e⟩)|⟨p,hp,e⟩)|e|e
  · cases e; exact Prune.parityTest_sound (List.all_eq_true.mp parityCases_ok _ hp)
  · cases e; exact test_sound (d := p.2) (List.all_eq_true.mp growth_ok p hp)
  · cases e; exact pair_sound (w := p.1.2.1) (p := p.2.1) (m := 2) (n := p.2.2) (List.all_eq_true.mp pairOK p hp)
  · cases e; exact Lift.Cert.sound (List.all_eq_true.mp Lift.liftCases_ok p hp)
  · cases e
    apply Stationary.check_sound
    exact List.any_eq_true.mpr ⟨p,hp,by simp [raw,table]⟩
  · cases e;exact Positive.sound (List.all_eq_true.mp positiveCases_ok p hp)
  · cases e;exact exceptional
  · cases e;rw [raw_spec]; exact Exceptional.reverse_class exceptional

end ClockSpectra.Decision
