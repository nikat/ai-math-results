import MSSC.KeyRun

/-! A decrement selects a key. The count is consumed before
the next group overwrites the common workspace. -/
namespace MSSC.RAM.Flow.KeyK
open Covering Covering.Tier Covering.Join AxisK

variable {n β k q Q d H W A r : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def body := Cmd.seq decrement (.seq count add)

def value (s : Plan n) (u : Mask.Addr s.D.bits) (β k Q : Nat) (f g h : Table n) :=
  s.hits u Q (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)

def bound (s : Plan n) (d : Nat) (u : Mask.Addr s.D.bits) (i : Nat) :=
  ShapeK.keyPrice s.B.length n + s.tallyKeyCost d u i + 8

theorem body_eval (rd : KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (one : m 3 = 1) (key : m 43 = ↑(r+1 : Nat)) (old : m (d+2) = A)
    (small : r < 2^n) (cap : A + value s u β k Q f g h r ≤ 2^n * 2^n)
    (lo : 135*2^n ≤ d) (far : Addr H W (within s d)) :
    ∃ t l, l ≤ bound s (digits n β q) u r ∧ Eval H W body m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 43 = r ∧ t (d+2) = ↑(A+value s u β k Q f g h r : Nat) ∧
      t 27 = ↑(A+value s u β k Q f g h r : Nat) ∧ Frame s d m t := by
  have base := ShapeK.base_eq (s:=s) (d:=d)
  have endAt := within_eq (s:=s) (d:=d)
  obtain ⟨v,ev,group,keep⟩ := decrement_eval one key (far.down (by omega)) (far.down (by omega))
  have first : Frame s d m v := fun i hi _ _ => keep _ hi.2
  obtain ⟨w,l,time,run,out,fr⟩ := count_eval s u ⟨r,small⟩ (carry s u rd lo first)
    hk pos fits bits group lo far
  have mid (j : Nat) (hj : kept j) (away : j < ShapeK.base s d ∨ within s d ≤ j) :=
    (fr j hj.1 away).trans (keep j hj.2)
  have size (x : Nat) (le : x ≤ 2^n * 2^n) : Data W (x : Int) := by
    rw [← Nat.pow_add] at le
    exact Nat.le_trans (Kron.width_of_pow (m:=n+n) (by simpa using le))
      (by unfold digits at bits; omega)
  change w 27 = ↑(value s u β k Q f g h r) at out
  obtain ⟨t,done,z,unit,total,result,save⟩ :=
    add_eval ((mid 49 (by decide) (by omega)).trans rd.fixed.ptr)
      ((mid (d+2) (by unfold kept QuotaK.retained; omega) (by omega)).trans old)
      out (by omega) (far.down (by omega)) (size _ (by omega)) (size _ cap)
  refine ⟨_,_,?_,ev.seq (run.seq done),z,unit,?_,total,result,?_⟩
  · unfold bound
    change l ≤ ShapeK.keyPrice s.B.length n + s.tallyKeyCost (digits n β q) u r at time
    omega
  · exact (save 43 (by decide) (by decide) (by decide) (by decide) (by omega)).trans
      ((fr 43 (by decide) (by omega)).trans group)
  · intro j hj ne away
    refine Eq.trans ?_ (mid j hj away)
    unfold kept QuotaK.retained at hj
    exact save _ (by omega) (by omega) (by omega) (by omega) ne

end MSSC.RAM.Flow.KeyK
