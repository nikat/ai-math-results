import MSSC.AxisMode

/-! Traverse an axis in either direction. The address after the last
iteration can equal the first destination, since it is never read. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n β i r b H W : Nat} {j : Tint} {rev : Bool} {m : Mem}
  {source : Nat → Int}

def loop : Cmd := .loop 11 2 body

theorem offset_succ (β i : Nat) : offset β (i+1) = offset β i + ↑(2^(β+5) : Nat) := by
  rw [offset,offset,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,Int.natCast_pow]
  rfl

theorem loop_eval (ptr : m 4 = pointer n j rev i) (step : m 5 = stride j rev)
    (div : m 6 = divisor j) (sgn : m 7 = sign j rev) (zero : m 2 = 0) (one : m 3 = 1)
    (inc : m 10 = ↑(2^(β+5) : Nat)) (rem : m 11 = r) (out : m 12 = ↑(b+i : Nat))
    (cur : m 13 = offset β i) (size : i+r = 2^n)
    (lo : 132*2^n ≤ b) (last : Addr H W (b+2^n))
    (range : ∀ l, l < 2^n → 64 ≤ pointer n j rev l ∧ pointer n j rev l < 132*2^n)
    (next : ∀ l, l < 2^n → (pointer n j rev l : Int) + stride j rev =
      ↑(pointer n j rev (l+1)))
    (endptr : ∀ l, l < 2^n → pointer n j rev (l+1) ≤ 132*2^n)
    (read : ∀ l, l < 2^n → m (pointer n j rev l) = source l)
    (fit : ∀ l, l < 2^n → Data W (source l) ∧ Data W (source l/divisor j) ∧
      Data W (source l/divisor j*sign j rev) ∧
      Data W (source l/divisor j*sign j rev + offset β l) ∧ Data W (offset β (l+1))) :
    ∃ t, Eval H W loop m t (11*r+1) ∧
      (∀ l, i ≤ l → l < 2^n → t (b+l) = source l/divisor j*sign j rev + offset β l) ∧
      (∀ u, u < 4 ∨ 5 ≤ u ∧ u < 11 ∨ 15 ≤ u → u < b+i ∨ b+2^n ≤ u → t u = m u) := by
  have low : 80 ≤ b := by have := Nat.two_pow_pos n; omega
  have reg := last.down (j:=11) (by omega)
  induction r generalizing i m with
  | zero =>
    exact ⟨m,.done reg (by omega),fun _ _ _ => by omega,fun _ _ _ => rfl⟩
  | succ r ih =>
    have hi : i < 2^n := by omega
    have src := last.down (j:=pointer n j rev i) (by have := range i hi; omega)
    have after := last.down (j:=pointer n j rev (i+1)) (by have := endptr i hi; omega)
    obtain ⟨dl,dq,ds,dt,dv⟩ := fit i hi
    rw [offset_succ] at dv
    obtain ⟨s,run,value,ptr',out',rem',cur',keep⟩ :=
      body_eval ptr step div sgn inc rem out cur one (read i hi) (by omega)
        src (last.down (by omega)) (next i hi) after (last.down (by omega)) dl dq ds dt dv
    have same (u : Nat) (hu : u < 4 ∨ 5 ≤ u ∧ u < 11 ∨ 15 ≤ u) (ne : u ≠ b+i) :
        s u = m u := keep u (by omega) (by omega) (by omega) (by omega) (by omega) ne
    have inputs (l : Nat) (hl : l < 2^n) : s (pointer n j rev l) = source l := by
      have := range l hl
      exact (same _ (by omega) (by omega)).trans (read l hl)
    have z := (same 2 (by decide) (by omega)).trans zero
    obtain ⟨t,tail,values,frame⟩ := ih ptr'
      ((same 5 (by decide) (by omega)).trans step)
      ((same 6 (by decide) (by omega)).trans div)
      ((same 7 (by decide) (by omega)).trans sgn)
      z ((same 3 (by decide) (by omega)).trans one)
      ((same 10 (by decide) (by omega)).trans inc) rem' out'
      (cur'.trans (offset_succ β i).symm) (by omega) inputs
    rw [show 11*(r+1)+1 = 1+9+1+(11*r+1) by omega]
    refine ⟨_,.again reg (by omega) run (reg.down (by decide)) (Int.le_of_eq z) tail,?_,?_⟩
    · intro l start finish
      by_cases eq : l = i
      · subst l
        exact (frame _ (by omega) (by omega)).trans value
      · exact values l (by omega) finish
    · intro u hu away
      exact (frame u hu (by omega)).trans (same u hu (by omega))

end MSSC.RAM.Flow.AxisK
