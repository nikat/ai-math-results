import MSSC.HistBody
import MSSC.HistMath

/-! Accumulate directly from the input stream for this modulus.
Every iteration costs 18 instructions, independently of collisions. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}

variable {xs : List (Point p n)}

def loop := Cmd.loop 23 2 body

def Capacity (m : Mem) (y N r B L : Nat) :=
  ∀ j, y ≤ j → j < y+N → (m j).natAbs + r*B ≤ 2^L

theorem Capacity.next {d : Nat} {delta : Int} (cap : Capacity m y P (r+1) B L)
    (lo : 80 ≤ y) (bound : delta.natAbs ≤ B)
    (step : ∀ j, Keep j → t j = m j + (if j = d then delta else 0)) :
    Capacity t y P r B L := by
  intro j hj top
  have room := cap j hj top
  rw [Nat.succ_mul] at room
  rw [step _ (by unfold Keep; omega)]
  have small : (if j = d then delta else 0).natAbs ≤ B := by split <;> simp [bound]
  have := Int.natAbs_add_le (m j) (if j = d then delta else 0)
  omega

theorem loop_eval (pos : 0 < Q) (h : Head m a y (p^n) Q xs.length)
    (read : Stream m a xs) (lo : 80 ≤ y) (far : 80 ≤ a)
    (last : Addr H W (y+Q*p^n)) (end1 : Addr H W (a+3*xs.length))
    (sep : y+Q*p^n ≤ a ∨ a+3*xs.length ≤ y)
    (values : ∀ e ∈ xs, e.2.1.natAbs ≤ 2^w) (weights : ∀ e ∈ xs, e.2.2.natAbs ≤ B)
    (fits : Q ≤ 2^k) (bits : w+k+4 ≤ W)
    (cap : Capacity m y (Q*p^n) xs.length B L) (width : L+2 ≤ W) :
    ∃ t, Eval H W loop m t (18*xs.length+1) ∧
      (∀ j, Keep j → t j = m j + Scatter.increments j (entries pos y xs)) := by
  have reg := last.down (j:=23) (by omega)
  induction xs generalizing m a with
  | nil =>
    refine ⟨m,.done reg (by rw [h.rem]; simp),?_⟩
    intro j _
    simp [entries,Scatter.increments]
  | cons e xs ih =>
    obtain ⟨b,value,delta⟩ := e
    obtain ⟨src,keyIn,weight,rest⟩ := read
    let d := y+(key pos value).val*p^n+(index b).val
    have lt := SliceK.column_lt (key pos value) (index b).isLt
    have low : y ≤ d := by unfold d; omega
    have high : d < y+Q*p^n := by unfold d; omega
    rw [List.length_cons] at h end1 sep cap ⊢
    have room := cap d low high
    rw [Nat.succ_mul] at room
    have small : delta.natAbs ≤ B := weights _ List.mem_cons_self
    have val : value.natAbs ≤ 2^w := values _ List.mem_cons_self
    have fit (x : Int) (hx : x.natAbs ≤ 2^L) : Data W x :=
      Nat.le_trans (width_of_pow hx) width
    obtain ⟨s,ev,head,change⟩ := body_eval pos h src keyIn weight (index b).isLt lo far
      last end1 val fits bits (fit delta (by omega)) (fit (m d) (by omega))
      (fit (m d+delta) (by have := Int.natAbs_add_le (m d) delta; omega))
    have fresh : Stream s (a+3) xs := by
      apply stream_congr rest
      intro j hj top
      rw [change j (by unfold Keep; omega),ite_eq_right (show j ≠ d by omega),Int.add_zero]
    obtain ⟨t,tail,result⟩ := ih head fresh (by omega) (end1.down (by omega)) (by omega)
      (fun e he => values e (List.mem_cons_of_mem _ he))
      (fun e he => weights e (List.mem_cons_of_mem _ he)) (cap.next lo small change)
    rw [show 18*(xs.length+1)+1 = 1+16+1+(18*xs.length+1) by omega]
    refine ⟨_,.again reg (by rw [h.rem]; omega) ev (reg.down (by decide))
      (Int.le_of_eq head.zero) tail,?_⟩
    intro j hj
    rw [result j hj,change j hj,Int.add_assoc]
    rfl

theorem increments_outside (pos : 0 < Q) (xs : List (Point p n))
    (away : i < y ∨ y+Q*p^n ≤ i) : Scatter.increments i (entries pos y xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have := SliceK.column_lt (key pos e.2.1) (index e.1).isLt
    rw [entries,List.map_cons,Scatter.increments,←entries,ih,ite_eq_right (by omega),Int.add_zero]

end MSSC.RAM.Flow.HistK
