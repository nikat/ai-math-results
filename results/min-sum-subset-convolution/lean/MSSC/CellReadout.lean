import MSSC.Donors
import MSSC.DenseScore

/-!
Factor the counts from the masked sum for an entire cell. The test can
encode any previous coordinates and one new trial coordinate. It uses
the actual first argument even when it differs from the recipient.
-/
namespace MSSC.Covering
open Mixed Joint
variable {n : Nat}

abbrev Test (n : Nat) := Index n → Index n → Index n → Bool

def actual (r : Roles) (x : Cut n) (test : Test n) : Bool :=
  let d := roleCut r x
  test d.2 (other d.1 d.2) d.1

def trueCount (r : Roles) (xs : List (Cut n)) (test : Test n) :=
  (xs.filter fun x => actual r x test).length

namespace MapSpec

def readCount (m : MapSpec n) (r : Roles) (xs : List (Cut n)) (test : Test n) :=
  (xs.map fun x =>
    let d := roleCut r x
    m.dense d.2 (other d.1 d.2) d.1 test).sum

def reports (m : MapSpec n) (r : Roles) (xs : List (Cut n)) (test : Test n) :=
  moveCount (m.allMoves r xs) test

/-- J may have arbitrary bits outside the coordinates reached by the
map. All genuine operands must pass the size predicate. -/
def Fits (m : MapSpec n) (r : Roles) (xs : List (Cut n)) (J : Index n) : Prop :=
  ∀ x ∈ xs, let d := roleCut r x
    m.valid d.2 = true ∧
    ∀ a i, m.D a i = true → bitsOf (other d.1 d.2) i = bitsOf J i

theorem kernel_eq {m : MapSpec n} {R J : Index n}
    (hit : ∀ a i, m.D a i = true → bitsOf R i = bitsOf J i) :
    m.kernel R = m.kernel J := by
  have same (a : Mask.Addr m.bits) : m.fixed R a ↔ m.fixed J a := by
    constructor
    · intro h i hi
      cases he : m.D a i with
      | false => rfl
      | true => exact he.symm.trans (h i ((hit a i he).trans hi))
    · intro h i hi
      cases he : m.D a i with
      | false => rfl
      | true => exact he.symm.trans (h i ((hit a i he).symm.trans hi))
  simp only [kernel,same]

theorem readCount_eq (m : MapSpec n) (r : Roles) (xs : List (Cut n)) (J : Index n)
    (h : m.Fits r xs J) (test : Test n) :
    m.readCount r xs test = m.kernel J * trueCount r xs test + m.reports r xs test := by
  induction xs with
  | nil => simp [readCount,trueCount,reports,moveCount,allMoves]
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨valid,hit⟩ := h x List.mem_cons_self
    rw [readCount,List.map_cons,List.sum_cons]
    dsimp only
    rw [dense_eq m _ _ _ (roleCut_add r x) valid test,kernel_eq hit]
    unfold readCount trueCount reports moveCount allMoves at *
    rw [List.flatMap_cons,List.filter_append,List.length_append]
    unfold enumerateCut at *
    rw [List.filter_cons]
    cases cond : actual r x test <;>
      simp only [actual] at cond <;> simp [actual,cond,Nat.mul_succ] at * <;> omega

end MapSpec

def readRow (maps : Nat → MapSpec n) (r : Roles) (xs : List (Cut n))
    (J : Index n) (test : Test n) (opened : Bool) : DenseRow where
  isOpen := opened
  reported := (maps 0).reports r xs test
  kernel i := (maps i).kernel J
  dense i := (maps i).readCount r xs test

theorem readRow_exact (maps : Nat → MapSpec n) (r : Roles) (xs : List (Cut n))
    (J : Index n) (test : Test n) (opened : Bool) (last : Nat)
    (h : ∀ i ≤ last, (maps i).Fits r xs J) :
    (readRow maps r xs J test opened).Exact last (trueCount r xs test)
      (fun i => (maps i).reports r xs test) :=
  ⟨fun i _ => (maps i).kernel_pos J,
   fun i hi => (maps i).readCount_eq r xs J (h i hi) test,rfl⟩

end MSSC.Covering
