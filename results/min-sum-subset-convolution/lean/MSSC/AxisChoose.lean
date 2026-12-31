import MSSC.AxisRoute

/-! Choose a source role at run time without changing the role table.
The branch on the role number resolves zero first, then separates
one and two by testing the predecessor. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

def choose (i : Nat) (rev : Bool) (d : Nat) : Cmd :=
  .branch i 2
    (.seq (.op (.sub 14 i 3)) (.branch 14 2 (route 2 rev d) (route 1 rev d)))
    (route 0 rev d)

theorem choose_eval {n H W i d : Nat} {m : Mem} (j : Tint) (rev : Bool)
    (z : m 2 = 0) (one : m 3 = 1) (size : m 15 = ↑(2^n : Nat))
    (src : m i = j.val) (lo : 37 ≤ i) (top : i ≤ 39)
    (hi : d ≤ 134) (last : Addr H W (135*2^n)) :
    ∃ t l, l ≤ 16 ∧ Eval H W (choose i rev d) m t l ∧
      t 4 = ↑(pointer n j rev 0) ∧ t 5 = stride j rev ∧ t 6 = divisor j ∧
      t 7 = sign j rev ∧ t 11 = ↑(2^n : Nat) ∧ t 12 = ↑(d*2^n : Nat) ∧ t 13 = 0 ∧
      (∀ k, k < 4 ∨ 8 ≤ k ∧ k ≤ 10 ∨ 15 ≤ k → t k = m k) := by
  have pos := Nat.two_pow_pos n
  have ri := last.down (j:=i) (by omega)
  by_cases zero : j = 0
  · subst j
    obtain ⟨t,run,output⟩ := route_eval 0 rev z size hi last
    have off : m i ≤ 0 := by simp [src]
    exact ⟨t,12,by decide,.elseNonpos ri off run,output⟩
  have lt : j.val < 3 := j.isLt
  have ne : j.val ≠ 0 := fun h => zero (Fin.ext h)
  have bound : 0 < j.val := by omega
  have on : 0 < m i := by omega
  have r₂ := ri.down (j:=2) (by omega)
  have r₃ := ri.down (j:=3) (by omega)
  have r₁₄ := ri.down (j:=14) (by omega)
  let s := write m 14 (j.val-1 : Nat)
  have step := Eval.binary .sub (m:=m) r₁₄ ri r₃ (ri.down (j:=j.val-1) (by omega)).data
    (by rw [Bin.apply,src,one,Int.natCast_sub bound]; rfl)
  have sz : s 2 = 0 := by simp [s,write,z]
  have ss : s 15 = ↑(2^n : Nat) := by simp [s,write,size]
  have pred : s 14 = ↑(j.val-1 : Nat) := write_same ..
  obtain ⟨t,run,ptr,st,div,sgn,cnt,dst,off,save⟩ := route_eval j rev sz ss hi last
  have ret : t 2 ≤ 0 := Int.le_of_eq ((save 2 (by decide)).trans sz)
  have frame (k : Nat) (hk : k < 4 ∨ 8 ≤ k ∧ k ≤ 10 ∨ 15 ≤ k) : t k = m k :=
    (save k hk).trans (write_other (by omega) _ _)
  by_cases two : j = 2
  · have eq : j.val = 2 := by rw [two]; rfl
    have yes : 0 < s 14 := by omega
    rw [two] at run
    exact ⟨t,16,by decide,.thenPos ri on (step.seq (.thenPos r₁₄ yes run r₂ ret)) r₂ ret,
      ptr,st,div,sgn,cnt,dst,off,frame⟩
  · have ne₂ : j.val ≠ 2 := fun h => two (Fin.ext h)
    have no : s 14 ≤ 0 := by omega
    have eq : j = 1 := Fin.ext (show j.val = 1 by omega)
    rw [eq] at run
    exact ⟨t,15,by decide,.thenPos ri on (step.seq (.elseNonpos r₁₄ no run)) r₂ ret,
      ptr,st,div,sgn,cnt,dst,off,frame⟩

end MSSC.RAM.Flow.AxisK
