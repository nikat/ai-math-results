import MSSC.PackTrialAccess

/-! One full numerical batch. Unlike the tensor size, the repeated
offsets are charged only at visits to true cells. -/
namespace MSSC.Edition2.Dense
open Block Parcel Contraction FloorFilter.Packed CyclicBank

variable {m d r K J digit : Nat} {p : Sheet m d r}

def Parcel.paid (w : Parcel p) (e digit J : Nat) :=
  2^(w.v.D+e+(w.v.D+e+w.v.b+1)/digit)*J^w.v.b

def Parcel.price (w : Parcel p) (e len digit J : Nat) :=
  w.candidates + (w.paid e digit J+w.xLen+w.yLen+w.nTargets*4^len)

def Parcel.peak (w : Parcel p) (e len digit J K base : Nat) :=
  w.compactEnd base + 3*w.xLen + 3*w.yLen + 3*(w.nTargets*4^len) + 7 +
    (((w.v.D+e+w.v.b+1)+0+2)^RAM.Flow.FoldK.workDegree 0 digit+8*J^K)*
      w.paid e digit J + 1

namespace Trial
variable {I : Type} {S : Scope I} {w : I → Parcel p} {t : I → Trial}
    {dest H : I → Nat} {Z : CyclicBank.Plan p.A p.B p.C K J digit}

theorem Input.run (h : Input S (fun i => (w i).v.n) (fun i => (w i).v.cellCount) t)
    (data : Parcel.Input S w) (format : p.Format) (bin : Sparse.Binary Z)
    (kernel : Z.T = p.L.T.tensor) (o : Output) (l : Leg)
    (area : Contraction.Array S dest (fun i => Back.size o (w i).v l) H)
    (room : ∀ i, (w i).peak (bits (t i).cs) (t i).cs.length digit J K (S.h i) ≤ dest i) :
    ∃ out, Write (S.grow H) out
      (fun i => (w i).price (bits (t i).cs) (t i).cs.length digit J) ∧
      Effect S dest (fun i => Back.size o (w i).v l)
        (fun i => (t i).batch o l (w i)) out := by
  obtain ⟨out,cmd,eff⟩ := data.update (X:=fun i => (t i).first (w i).v.n)
    (Y:=fun i => (t i).second (w i).v.n) h.first h.second h.back h.cs.bits_read h.cs.short
    format bin kernel o l area room
  exact ⟨out,cmd,effect_congr eff (fun i j => (t i).batch_eq o l (w i) j)⟩

end Trial
end MSSC.Edition2.Dense
