import MSSC.PackRectangleCost
import MSSC.PackEventAccess

/-! Loop over keys with independent scratch dictionaries. At a
partial tag this is precisely the counting worker. -/
namespace MSSC.Edition2.Dense.Catalogue
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I J : Type} {S : Scope I} {D : Scope J}
    {q : J → I} {v : I → Pattern p} {w : ∀ i, Catalogue (v i)} {z : Binary.Zone}
    {t : I → Trial} {e b dest : I → Nat}

structure Input (S : Scope I) {v : I → Pattern p} (w : ∀ i, Catalogue (v i))
    (z : Binary.Zone) : Prop where
  count : Reads S (fun i => (w i).n)
  price : ∀ i, (w i).Priced z
  body : Rectangle.Input (S.pick (fun i => (w i).n))
    (v:=fun i => v i.1) (fun i => (w i.1).rect i.2)

namespace Input
variable (h : Input S w z)
include h

theorem view (ctx : View S D q) :
    Input D (v:=fun i => v (q i)) (fun i => w (q i)) z :=
  ⟨h.count.view ctx,fun _ => h.price _,h.body.grow (ctx.borrow.pick _).toExtends⟩

theorem program (g : Trial.Input S (fun i => (v i).n) (fun i => (v i).cellCount) t)
    (o : Output) (l : Leg) (emit : Bool) (P : Reads S e) (E : Poly S.n e) (B : Reads S b)
    (base : Reads S S.h) (room : ∀ i, S.h i + (v i).scanSpace ≤ dest i) :
    Increment S dest (fun i => if emit then Back.size o (v i) l else 1)
      (fun i => (w i).bill (t i) o l emit (e i) (b i))
      (fun i j => (v i).sweep (Rectangle.paid (v:=v i) (t i) o l emit (e i) (b i) j)) := by
  let n := fun i => (w i).n
  have ctx := View.pick S n
  have safe (i : Cursor n) : (S.pick n).h i+2*((w i.1).rect i.2).right+1 ≤ dest i.1 := by
    have ok := room i.1
    unfold Pattern.scanSpace at ok
    have lim := (h.price i.1).small i.2
    rw [ctx.high]
    omega
  have step := h.body.program (g.grow ctx.extendsTo) o l emit (P.view ctx) (E.view ctx)
    (B.view ctx) (base.view ctx) safe
  have low (i : I) : S.h i ≤ dest i := Nat.le_trans (Nat.le_add_right ..) (room i)
  have act := Increment.loop (L:=fun i => if emit then Back.size o (v i) l else 1)
    h.count step low
  apply act.congr
  exact fun i j => (w i).sweep (h.price i).exact
    (Rectangle.paid (v:=v i) (t i) o l emit (e i) (b i) j)

theorem counter (base : Reads S S.h) (t : I → Trial) : Trial.Counter S v z t := by
  intro U F y ctx u g _ e b dest P E B _ space
  have start : Reads F F.h := (base.view ctx).congr fun i => (ctx.high i).symm
  have act := (h.view ctx).program g .cell .z false P E B start space
  exact act.mono fun i => (w (y i)).tally z (u i) .cell .z (e i) (b i) (h.price _)

theorem report (g : Trial.Input S (fun i => (v i).n) (fun i => (v i).cellCount) t)
    (o : Output) (l : Leg) (base : Reads S S.h)
    (room : ∀ i, S.h i + (v i).scanSpace ≤ dest i) {a : I → Nat}
    (hits : ∀ i, (v i).sweep (Rectangle.totalHits (v:=v i) (t i) true (bits (t i).cs) 0)
      ≤ ↑(a i)) :
    Increment S dest (fun i => Back.size o (v i) l)
      (fun i => (v i).scanCost z (t i).cs.length + a i)
      (fun i j => (v i).sweep (Rectangle.paid (v:=v i) (t i) o l true (bits (t i).cs) 0 j)) :=
  (h.program g o l true g.cs.bits_read g.cs.short (Reads.const S 0) base room).mono
    (fun i => (w i).report z (t i) o l _ _ (h.price i) (hits i))

end Input
end MSSC.Edition2.Dense.Catalogue
