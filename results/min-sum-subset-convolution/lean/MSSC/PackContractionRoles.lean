import MSSC.PackContractionRun

/-! Free a fixed leg of the contraction and sum separately at each
of its original destinations. -/
namespace MSSC.Edition2.Dense.Contraction
open CyclicBank Sparse MSSC.Edition2.Suffix

inductive Leg | x | y | z deriving DecidableEq

variable {a b c K J digit : Nat} {I : Type} {S : Scope I}
    {t : I → Contraction a b c} {dest L H : I → Nat}
    {Z : CyclicBank.Plan a b c K J digit}

def paired (t : Contraction a b c) (Z : CyclicBank.Plan a b c K J digit)
    (l : Leg) (j : Nat) :=
  match l with
  | .x => probe (2^t.e) Z.T t.d (t.x.select j).list t.y.list t.z.list
  | .y => probe (2^t.e) Z.T t.d t.x.list (t.y.select j).list t.z.list
  | .z => probe (2^t.e) Z.T t.d t.x.list t.y.list (t.z.select j).list

def indexed (t : Contraction a b c) (l : Leg) (L : Nat) :=
  match l with
  | .x => t.first.Inside L
  | .y => t.second.Inside L
  | .z => t.Inside L

theorem effect_congr {out : I → RAM.Flow.Mem} {f g : I → Nat → Int}
    (h : Effect S dest L f out) (e : ∀ i j, f i j = g i j) : Effect S dest L g out :=
  (funext fun i => funext (e i) : f=g) ▸ h

theorem Input.free (h : Input S t) (bin : Sparse.Binary Z) (l : Leg)
    (area : Array S dest L H) (enough : ∀ i, (t i).peak digit J K (S.h i) ≤ dest i)
    (ok : ∀ i, (t i).indexed l (L i)) :
    ∃ out, Write (S.grow H) out (fun i => (t i).price digit J) ∧
      Effect S dest L (fun i => (t i).paired Z l) out := by
  cases l with
  | z =>
    obtain ⟨out,cmd,h⟩ := h.run bin area enough ok
    exact ⟨out,cmd,effect_congr h (fun _ _ => Bundle.dot ..)⟩
  | x =>
    have p : Sparse.Binary Z.turn := fun i j k => bin k i j
    obtain ⟨out,cmd,h⟩ := h.first.run p area
      (fun i => ((t i).first_peak (S.h i)).symm ▸ enough i) ok
    exact ⟨out,cmd.mono (fun i => Nat.le_of_eq (t i).first_price),
      effect_congr h (fun i j => Bundle.dot_first (t i).x (t i).y (t i).z _ Z.T _ j)⟩
  | y =>
    have p : Sparse.Binary Z.turn.turn := fun i j k => bin j k i
    obtain ⟨out,cmd,h⟩ := h.second.run p area
      (fun i => ((t i).second_peak (S.h i)).symm ▸ enough i) ok
    exact ⟨out,cmd.mono (fun i => Nat.le_of_eq (t i).second_price),
      effect_congr h (fun i j => Bundle.dot_second (t i).x (t i).y (t i).z _ Z.T _ j)⟩

end MSSC.Edition2.Dense.Contraction
