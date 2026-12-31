import MSSC.MountSource
import MSSC.MountFields
import MSSC.MountInstall
import MSSC.MountWords

/-! For each split, reset the moving reader, set the four parameters
of the correction pass and initialize all dense slots to zero. -/
namespace MSSC.RAM.Flow.MountK
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {ls : List (Join.Label n)} {slots : List Nat}

structure Plan (n : Nat) where
  root : Part n → Nat
  pt : Part n → Nat
  work : Part n → Nat
  keys : Part n → List (Join.Label n)

namespace Plan
variable (A : Plan n) (p : Part n) (ps : List (Part n)) (i J B : Nat)

def setup := A.root p-offset J-3

def heads := words (A.setup p J) (header p i (A.pt p) (A.work p) B (A.keys p))

def packet := words (A.pt p) (blank p i (A.work p) (A.keys p))

def fields := A.heads p i J B ++ A.packet p i

def set := (ps.flatMap fun p => A.fields p i J B).map Prod.fst

def writes := (A.root p+2,0) :: A.fields p i J B

def table := ps.flatMap fun p => A.writes p i J B

def state (d x count : Nat) (base : Nat) (xs : List Nat) :=
  [(d-2,count),(d-1,x)] ++ (A.table ps i J B ++ words base xs)

theorem writes_length : (A.writes p i J B).length = 2*(A.keys p).length+13 := by
  rw [writes,List.length_cons,fields,List.length_append,heads,packet,
    words_length,words_length,blank_length,header_length]
  omega

theorem table_length :
    (A.table ps i J B).length = 2*(ps.map fun p => (A.keys p).length).sum+13*ps.length := by
  induction ps with
  | nil => simp [table]
  | cons p ps ih =>
    rw [table,List.flatMap_cons,List.length_append,writes_length,← table,ih,List.map_cons,
      List.sum_cons,List.length_cons,Nat.mul_add]
    omega

theorem state_length (d x count base : Nat) (xs : List Nat) :
    (A.state ps i J B d x count base xs).length =
      2 + (2*(ps.map fun p => (A.keys p).length).sum+13*ps.length + xs.length) := by
  rw [state,List.length_append,List.length_append,table_length,words_length]
  rfl

end Plan
end MSSC.RAM.Flow.MountK
