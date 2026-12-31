import MSSC.MosaicParts
import MSSC.MosaicGrid
import MSSC.MosaicRight

/-! The two lists on the left each supply one component of every
local letter. Their masks live on complementary coordinate sets. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle GridK Kron FuseK DonorK

variable {n m t u v b c s r d w : Nat}

variable {K L β k q H W V i a x y z : Nat} {f g h : Table n} {ρ : Roles} {st : Mem}

structure Code (n t m u v b w d : Nat) where
  parts : Parts n t
  tag : Head n t → Word u m
  first : Index n → Word v m
  second : Index n → Word b m
  loc : Fin d → Fin w → Option (Fin n)
  off : ∀ i k j, loc i k = some j → parts.field j = false

namespace Code

variable (C : Code n t m u v b w d)

def letters (x : Head n t) : Word (u*v) m :=
  fun j => pairFin (C.tag (C.parts.get x) j) (C.first (innerMask C.parts.field x.2) j)

theorem letters_put {a : Head n t} {E : Index n}
    (ha : a ∈ C.parts.heads) (hE : E ∈ C.parts.tails) (j : Fin m) :
    C.letters (C.parts.put a E) j = pairFin (C.tag a j) (C.first E j) := by
  rw [letters,C.parts.get_put ha,C.parts.tail_put _ hE]

def inputs (D : MapSpec n) (C : Code n D.bits m u v b w d) :
    Inputs D (u*v) b w d m where
  xs := C.parts.left
  ys := C.parts.right
  A := C.letters
  B := C.second
  U := fun x => pack C.loc x.2
  W := pack C.loc
  left := C.parts.left_nodup
  right := C.parts.rn

def entry (X : Table n) (a : Head n t) (E : Index n) : Raw (u*v) m w d :=
  (fun j => pairFin (C.tag a j) (C.first E j),pack C.loc E,X (C.parts.put a E).2,1)

def rawX (X : Table n) := C.parts.heads.flatMap fun a => C.parts.tails.map (C.entry X a)

def rawB (Y : Table n) := rawY C.parts.right C.second C.loc Y

variable (D : MapSpec n) (U : Code n D.bits m u v b w d)

theorem rawX_eq (X : Table n) :
    U.rawX X = (inputs D U).xs.map ((inputs D U).X X) := by
  change _ = U.parts.left.map _
  rw [Parts.left,List.map_flatMap,rawX,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  rw [List.map_map]
  apply List.map_congr_left
  intro E hE
  change _ = (U.letters (U.parts.put a E),pack U.loc (U.parts.put a E).2,_,_)
  rw [show U.letters (U.parts.put a E) = _ from funext (U.letters_put ha hE)]
  simp only [entry,Parts.put,pack_outside U.parts.field U.loc U.off]

theorem rawB_eq (Y : Table n) :
    U.rawB Y = (inputs D U).ys.map ((inputs D U).Y Y) := rfl

end Code

end MSSC.RAM.Flow.MosaicK
