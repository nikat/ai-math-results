import MSSC.BundlePart

/-! Counts and capacities are additive across splits. A common address
width also lets the bundle subtract all report payments before a single
exact division. All sums preserve multiplicities. -/
namespace MSSC.Covering.Bundle
open Mixed ExactFilter RAM.Flow

variable {n V K bits : Nat} {r : Roles} (p : Part n) (β k : Nat) (f g h : Table n)
  (ps : List (Part n))

theorem genuine_events (uniform : Uniform ps r K) :
    (genuine β k f g h ps r K).events =
      ps.flatMap (fun p => (p.genuine β k f g h).events) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun x hx => uniform x (List.mem_cons_of_mem _ hx))
    have role := (uniform p List.mem_cons_self).1
    simp only [genuine,Joint.genuine,active,List.flatMap_cons,List.flatten_append,
      List.map_append] at tail ⊢
    rw [tail]
    simp only [Part.genuine,CellSumK.original,Part.active,Joint.genuine,role]

theorem count_genuine (V : Nat) (uniform : Uniform ps r K) :
    count V (genuine β k f g h ps r K) =
      (ps.map fun p => count V (p.genuine β k f g h)).sum := by
  rw [count,genuine_events β k f g h ps uniform,List.filter_flatMap,List.length_flatMap]
  rfl

theorem cap_genuine (uniform : Uniform ps r K) :
    (genuine β k f g h ps r K).cap =
      (ps.map fun p => (p.genuine β k f g h).cap).sum := by
  induction ps with
  | nil => simp [genuine,Joint.genuine,active]
  | cons p ps ih =>
    have tail := ih (fun x hx => uniform x (List.mem_cons_of_mem _ hx))
    have cap := (uniform p List.mem_cons_self).2.2
    simp only [genuine,Joint.genuine,active,List.flatMap_cons,List.length_append,
      Nat.mul_add,List.map_cons,List.sum_cons] at tail ⊢
    rw [tail]
    simp only [Part.genuine,CellSumK.original,Part.active,Joint.genuine,cap]

theorem Part.count_pool (i V : Nat) :
    count V (p.pool β k f g h i) = p.hits β k f g h i V :=
  (p.plan.stage_answer p.field p.opened p.maps i β k V f g h).symm

theorem count_pool (i V : Nat) :
    count V (pool β k f g h ps i) = (ps.map fun p => p.hits β k f g h i V).sum := by
  simp only [count,pool,List.filter_flatMap,List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun p _ => p.count_pool β k f g h i V)

theorem cap_pool (i : Nat) :
    (pool β k f g h ps i).cap = (ps.map fun p => (p.pool β k f g h i).cap).sum :=
  List.length_flatMap

theorem cap_pool_hits (i : Nat) :
    (pool β k f g h ps i).cap = (ps.map fun p => p.hits β k f g h i 1).sum := by
  rw [←count_pool,count]
  rw [List.filter_eq_self.mpr (fun e _ => by simp [keep,ExactFilter.hit])]
  rfl

def Part.deduction (i : Nat) (pos : 0 < V) (d : Nat) :=
  CellSumK.deduction p.plan p.field p.opened p.maps β k f g h i pos d

theorem gross_eq (i : Nat) (pos : 0 < V) (d : Nat) (uniform : Uniform ps r K)
    (same : ∀ p ∈ ps, (p.maps i).bits = bits) :
    (ps.map fun p => p.gross β k f g h i V).sum =
      2^bits * count V (genuine β k f g h ps r K) +
        (ps.map fun p => p.deduction β k f g h i pos d).sum := by
  rw [count_genuine β k f g h ps V uniform]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have tail := ih (fun x hx => uniform x (List.mem_cons_of_mem _ hx))
      (fun x hx => same x (List.mem_cons_of_mem _ hx))
    have head : p.gross β k f g h i V =
        2^bits * count V (p.genuine β k f g h) + p.deduction β k f g h i pos d := by
      rw [←same p List.mem_cons_self]
      exact CellSumK.gross_eq p.plan p.field p.opened p.maps β k f g h i pos d
        (uniform p List.mem_cons_self).2.1
    simp only [List.map_cons,List.sum_cons,head,tail,Nat.mul_add]
    omega

end MSSC.Covering.Bundle
