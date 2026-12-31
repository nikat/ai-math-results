import MSSC.GatherLookup
import MSSC.GatherStore

/-! Convert one two-cell label into a three-cell raw record. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

def step (side : Bool) := Cmd.seq OrderK.fetch (.seq (lookup side) store)

theorem step_eval (side : Bool) (i : Label n) (h : Tables m H W x y z g X Y Z)
    (p : StateAt m a b (r+1)) (fst : m a = i.1.val) (snd : m (a+1) = i.2.val)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+2*(r+1))) (far : Addr H W (b+3))
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (bits : n+B+4 ≤ W) :
    ∃ t, Eval H W (step side) m t (5+(lookupCost side+6)) ∧ StateAt t (a+2) (b+3) r ∧
      t b = g.val ∧ t (b+1) = (record side g X Y Z i).2.1 ∧
      t (b+2) = (record side g X Y Z i).2.2 ∧ Keep b 1 m t := by
  obtain ⟨s,ev,u,v,src,len,save⟩ := OrderK.fetch_eval (w:=n) p.src p.len p.one fst snd lo last
    (by omega) (by omega) (by omega)
  have same (j : Nat) (hj : j < 13 ∨ 22 < j ∨ j = 21) :=
    save j (by omega) (by omega) (by omega) (by omega)
  have state := h.change (t:=s) (N:=0) (b:=80) (by decide)
    ⟨Or.inr h.lx,Or.inr h.ly,Or.inr h.lz⟩ (fun j hj _ => same j (by omega))
  obtain ⟨d,take,val,tag,dv,dd,fr⟩ :=
    lookup_eval side i state ((same _ (by decide)).trans p.zero)
      ((same _ (by decide)).trans p.one) u v hx hy hz bits
  have fix (j : Nat) (hj : j < 13 ∨ 22 < j ∨ j = 21) :=
    (fr j (by omega) (by omega) (by omega)).trans (same j hj)
  have dg : Data W (g.val : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by omega)) (by omega)
  obtain ⟨t,emit,key,l,r',dst,hold⟩ := store_eval ((fix _ (by decide)).trans h.key)
    val tag ((fix _ (by decide)).trans p.dst) ((fix _ (by decide)).trans p.one) hi far dg dv dd
  have frame : Keep b 1 m t :=
    fun j hj away => (hold j (by omega) (by omega) (by omega) (by omega)).trans (fix j (by omega))
  have kept (j : Nat) (hj : j = 20 ∨ j = 22) :=
    (hold j (by omega) (by omega) (by omega) (by omega)).trans
      (fr j (by omega) (by omega) (by omega))
  exact ⟨_,ev.seq (take.seq emit),
    ⟨(frame 2 (by decide) (by omega)).trans p.zero,(frame 3 (by decide) (by omega)).trans p.one,
      (kept 20 (by decide)).trans src,dst,(kept 22 (by decide)).trans len⟩,
    key,l,r',frame⟩

end MSSC.RAM.Flow.GatherK
