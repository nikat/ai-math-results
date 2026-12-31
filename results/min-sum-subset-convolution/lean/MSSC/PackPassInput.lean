import MSSC.PackPassHistory
import MSSC.PackScratchIncrement

/-! One common budget controls every orientation of a corrected
trial and every prefix of the mask. The worker remains callable
when live flags and other temporary tables extend the heap. -/
namespace MSSC.Edition2.Dense
open Block Contraction Parcel FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I J : Type} {S : Scope I}
    {D : Scope J} {q : J → I} {w : I → Pass p} {T R : I → Nat}

theorem Mode.source {n : I → Nat} {f : I → Feed}
    (u : Mode) (l : Leg) (a : Parcel.Source S n f) :
    Parcel.Source S n (fun i => u.feed l (f i)) := by
  intro J D q ctx k idx small
  obtain ⟨x,y⟩ := a ctx idx small
  refine ⟨x,?_⟩
  cases u <;> cases l <;> first | exact x | exact y | exact Read.literal _ 1

namespace Pass

def Worker (S : Scope I) (w : I → Pass p) (T R : I → Nat) : Prop :=
  ∀ {J : Type} {D : Scope J} {q : J → I}, Extends S D q →
    ∀ {j : J → Nat}, Reads D j → (∀ i, j i ≤ (w (q i)).last) →
    ∀ {t : J → Trial}, Trial.Input D (fun i => (w (q i)).v.n)
      (fun i => (w (q i)).v.cellCount) t →
    (∀ i, Rounds.Uniform (w (q i)).v.n (j i) (t i).cs) →
    ∀ (o : Output) (l : Leg) {dest : J → Nat}, Reads D D.h → Reads D dest →
    (∀ i, 80 ≤ D.h i) → (∀ i k, k < 80 → D.data i k = 0) →
    (∀ i, D.h i + R (q i) ≤ dest i) →
    Increment D dest (fun i => Back.size o (w (q i)).v l)
      (fun i => T (q i)) (fun i => (t i).corrected ((w (q i)).point (j i)) o l)

structure Input (S : Scope I) (w : I → Pass p) (T R : I → Nat) : Prop where
  pat : Pattern.Input S (fun i => (w i).v)
  second : Reads S (fun i => (w i).v.z.j)
  cells : Reads S (fun i => (w i).v.cellCount)
  cuts : Reads S (fun i => (w i).v.cutCount)
  size : Reads S (fun i => (w i).B)
  bnd : Poly S.n (fun i => (w i).B)
  X : Parcel.Source S (fun i => (w i).v.n) (fun i => (w i).X)
  Y : Parcel.Source S (fun i => (w i).v.n) (fun i => (w i).Y)
  Z : Parcel.Source S (fun i => (w i).v.n) (fun i => (w i).Z)
  reserve : Reads S R
  enough : ∀ i, (w i).v.cellCount ≤ T i
  work : Worker S w T R

namespace Input
variable (h : Input S w T R)
include h

theorem grow (ctx : Extends S D q) :
    Input D (fun i => w (q i)) (fun i => T (q i)) (fun i => R (q i)) :=
  ⟨h.pat.grow ctx,h.second.grow ctx,h.cells.grow ctx,h.cuts.grow ctx,h.size.grow ctx,
   h.bnd.grow ctx,Parcel.Source.grow (X:=fun i => (w i).X) h.X ctx h.pat.masks,
   Parcel.Source.grow (X:=fun i => (w i).Y) h.Y ctx h.pat.masks,
   Parcel.Source.grow (X:=fun i => (w i).Z) h.Z ctx h.pat.masks,
   h.reserve.grow ctx,fun _ => h.enough _,fun ref => h.work (ctx.trans ref)⟩

theorem last : Reads S (fun i => (w i).last) :=
  Rounds.read_jMax h.pat.n h.pat.N h.cuts (fun _ => Pass.short _)

theorem limit : Poly S.n (fun i => (w i).last) :=
  Rounds.length_poly (K:=fun i => (w i).v.cutCount) h.pat.N (fun _ => Pass.short _)

theorem stages : Reads S (fun i => (w i).stages) :=
  (Gauss.read_log h.cells.significant h.cells.bits_poly h.cells
    (fun _ => Significant.bits_lt _)).add (.const _ 1)

theorem polynomial : Poly S.n (fun i => (w i).stages) :=
  h.cells.log_poly.add (.const _ 1)

theorem trial {cs : I → Lanes} (a : Packed.Input S (fun i => (cs i).val))
    (mode : Mode) {gate : I → Nat → Int}
    (b : Read (S.pick (fun i => (w i).v.cellCount)) (fun i => gate i.1 i.2.val)) :
    Trial.Input S (fun i => (w i).v.n) (fun i => (w i).v.cellCount)
      (fun i => (w i).trial (cs i) mode (gate i)) :=
  ⟨h.pat.n,h.pat.N,mode.source (S:=S) (n:=fun i => (w i).v.n) .x (f:=fun i => (w i).X) h.X,
    mode.source (S:=S) (n:=fun i => (w i).v.n) .y (f:=fun i => (w i).Y) h.Y,mode.source (S:=S) (n:=fun i => (w i).v.n) .z (f:=fun i => (w i).Z) h.Z,
    b,a,Reads.const _ 0⟩

theorem unit {cs : I → Lanes} (a : Packed.Input S (fun i => (cs i).val)) (mode : Mode) :
    Trial.Input S (fun i => (w i).v.n) (fun i => (w i).v.cellCount)
      (fun i => (w i).unitTrial (cs i) mode) :=
  h.trial (cs:=cs) (gate:=fun _ _ => 1) a mode (Read.literal _ 1)

end Input
end Pass
end MSSC.Edition2.Dense
