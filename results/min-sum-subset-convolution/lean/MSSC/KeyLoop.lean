import MSSC.KeyStep

/-! Process the keys in descending order. The accumulator plus all
unvisited hits remains constant across an iteration. -/
namespace MSSC.RAM.Flow.KeyK
open Covering Covering.Tier Covering.Join AxisK

variable {n β k q Q d H W A r : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def loop := Cmd.loop 43 2 body

def subtotal (s : Plan n) (u : Mask.Addr s.D.bits) (β k Q : Nat) (f g h : Table n) (r : Nat) :=
  ((List.range r).map (value s u β k Q f g h)).sum

def work (s : Plan n) (d : Nat) (u : Mask.Addr s.D.bits) (r : Nat) :=
  r * (ShapeK.keyPrice s.B.length n + 10) + ((List.range r).map (s.tallyKeyCost d u)).sum + 1

theorem more :
    subtotal s u β k Q f g h (r+1) = subtotal s u β k Q f g h r + value s u β k Q f g h r := by
  rw [subtotal,subtotal,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
    List.sum_singleton]

theorem work_more : work s d u (r+1) = work s d u r + bound s d u r + 2 := by
  rw [work,work,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
    List.sum_singleton,Nat.succ_mul,bound]
  omega

theorem loop_eval (rd : KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (z : m 2 = 0) (one : m 3 = 1) (key : m 43 = r) (old : m (d+2) = A)
    (val : 0 < r ∨ m 27 = A) (small : r ≤ 2^n)
    (cap : A+subtotal s u β k Q f g h r ≤ 2^n*2^n)
    (lo : 135*2^n ≤ d) (far : Addr H W (within s d)) :
    ∃ t l, l ≤ work s (digits n β q) u r ∧ Eval H W loop m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(A+subtotal s u β k Q f g h r : Nat) ∧ Frame s d m t := by
  have reg := far.down (j:=43) (by rw [within_eq]; have := Nat.two_pow_pos n; omega)
  induction r generalizing m A with
  | zero =>
    refine ⟨m,1,?_,.done reg (by simp [key]),z,one,?_,fun _ _ _ _ => rfl⟩
    · simp [work]
    · simpa [subtotal] using val.resolve_left (Nat.lt_irrefl _)
  | succ r ih =>
    rw [more] at cap
    obtain ⟨v,l,time,ev,z',one',key',old',val',fr⟩ :=
      body_eval s u rd hk pos fits bits one key old (by omega) (by omega) lo far
    obtain ⟨t,j,lim,run,zero,unit,out,last⟩ :=
      ih (carry s u rd lo fr) z' one' key' old' (.inr val') (by omega) (by omega)
    refine ⟨_,_,?_,.again reg (by rw [key]; omega) ev (reg.down (by decide))
      (Int.le_of_eq z') run,zero,unit,?_,fun i hi ne away =>
        (last i hi ne away).trans (fr i hi ne away)⟩
    · rw [work_more]
      omega
    · rw [more,← Nat.add_assoc,Nat.add_right_comm A]
      exact out

end MSSC.RAM.Flow.KeyK
