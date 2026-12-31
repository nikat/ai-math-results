import MSSC.PackRectangleLoop
import MSSC.PackEventProgram
import MSSC.PackScratchIncrement

/-! The same combinatorial index supports both tag selection and
the final signed refund. No book of tags or numerical answer is
provided by the caller. -/
namespace MSSC.Edition2.Dense
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r K J digit : Nat} {p : Sheet m d r} {z : Binary.Zone} {v : Pattern p}
    {w : Catalogue v} {t : Trial} {a : Nat}

theorem Catalogue.Priced.hits (h : w.Priced z) (cheap : Trial.Cheap v t)
    (le : a ≤ Tags.gain t.cs) :
    v.sweep (Rectangle.totalHits (v:=v) t true (Packed.bits t.cs) 0) ≤ ↑(v.pairPrice z/2^a) := by
  rw [Trial.Cheap,w.pairs_eq z h] at cheap
  let x := v.sweep (Rectangle.totalHits (v:=v) t true (Packed.bits t.cs) 0)
  by_cases lo : x ≤ 0
  · exact Int.le_trans lo (Int.natCast_nonneg _)
  have k : (x.toNat:Int) = x := Int.toNat_of_nonneg (by omega)
  have mn : 2^Tags.gain t.cs * x.toNat ≤ v.pairPrice z := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,k]
    exact cheap
  have bound : x.toNat ≤ v.pairPrice z/2^a := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)) mn
  exact Int.le_trans (Int.le_of_eq k.symm) (Int.ofNat_le.mpr bound)

def Pattern.refundCost (v : Pattern p) (z : Binary.Zone) (len a : Nat) :=
  v.scanCost z len + v.pairPrice z/2^a

namespace Dispatch
variable {I : Type} {S : Scope I} {s : I → Dispatch p} {t : I → Trial}
    {dest gain : I → Nat} {ws : ∀ i, Catalogue (s i).v} {Z : CyclicBank.Plan p.A p.B p.C K J digit}

def charge (s : Dispatch p) (t : Trial) (z : Binary.Zone) (a digit J : Nat) :=
  s.price (Packed.bits t.cs) t.cs.length digit J + 2*s.v.refundCost z t.cs.length a

theorem Input.complete (h : Input S s)
    (book : Catalogue.Input S ws z)
    (data : Trial.Input S (fun i => (s i).v.n) (fun i => (s i).v.cellCount) t)
    (format : p.Format) (sound : ∀ i, (s i).v.Sound)
    (bin : Sparse.Binary Z) (kernel : Z.T = p.L.T.tensor) (o : Output) (l : Leg)
    (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (room : ∀ i, S.h i + (s i).v.scanSpace < dest i)
    (space : ∀ i, (s i).Space (Packed.bits (t i).cs) (t i).cs.length digit J K (S.h i) (dest i))
    (le : ∀ i, gain i ≤ Tags.gain (t i).cs) :
    Increment S dest (fun i => Back.size o (s i).v l)
      (fun i => (s i).charge (t i) z (gain i) digit J)
      (fun i => (t i).corrected (s i).v o l) := by
  obtain ⟨key,read,cap⟩ := Trial.Counter.program (H:=dest) data format sound base
    (addr.sub (.const _ 1)) reg zero (fun i => by have := room i;omega)
    (fun i => by have := room i;omega) (book.counter base t)
  have ctx := View.bind S (fun i => (key i:Int))
  have input := (data.grow ctx.extendsTo).tagged (z:=key) (Read.bound_arg S read.small)
  have refund := (book.view ctx).report (dest:=dest) input o l (base.view ctx)
    (fun i => Nat.le_of_lt (room i)) (a:=fun i => (s i).v.pairPrice z / 2^gain i)
    (fun i => (book.price i).hits (cap i).2 (le i))
  have corr := refund.congr (g:=fun i => ((t i).tagged (key i)).correction (s i).v o l)
    (fun i j => Trial.sweep_correction _ _ _ _ _)
  have signed := (h.view ctx).correct input format sound bin kernel o l space corr
  have work := read.increment base (fun i => Nat.le_refl (dest i)) signed
  apply work.mono
  intro i
  change (s i).v.scanCost z (t i).cs.length + ((s i).price (Packed.bits (t i).cs) (t i).cs.length digit J +
    (s i).v.refundCost z (t i).cs.length (gain i)) ≤ _
  unfold charge Pattern.refundCost
  have := Nat.zero_le ((s i).v.pairPrice z/2^gain i)
  omega

end Dispatch
end MSSC.Edition2.Dense
