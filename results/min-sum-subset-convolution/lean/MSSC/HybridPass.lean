import MSSC.HybridCheck
import MSSC.HybridWide
import MSSC.HybridSmall
import MSSC.WalkDirect

/-! Select a counting pass using two comparisons computed by the RAM.
Both comparisons use the header of the original input. -/
namespace MSSC.RAM.Flow.Hybrid
open Refine Scale

def choose (test yes no : Cmd) : Cmd :=
  .seq test (.branch 10 10 (.seq yes (.op (.literal 10 0))) no)

def code (D : Nat) (c : Cmd) : Cmd :=
  choose smallTest (choose (wideTest D) c Walk.direct) Radix.code

variable {n β T H W D : Nat} {f g : Table n} {c : Cmd}

private theorem select_pass {U : Nat} {test yes no : Cmd} {x : Int}
    (high : 256*2^n ≤ H) (bits : n+10 ≤ W)
    (run : ∀ m : Mem, m 0 = n → m 1 = β → ∃ t l, l ≤ U ∧ Eval H W test m t l ∧
      t 10 = x ∧ (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j → t j = m j))
    (left : 0 < x → ∃ L, U+3+L ≤ T ∧ Pass yes L H W β f g)
    (right : x ≤ 0 → ∃ L, U+1+L ≤ T ∧ Pass no L H W β f g) :
    Pass (choose test yes no) T H W β f g := by
  intro k hk m s
  have reg : Addr H W 10 := (end_addr n high bits).down (by unfold recordAddr; omega)
  obtain ⟨u,i,cap,ev,eq,fr⟩ := run m s.arrays.size s.arrays.bits
  have su := scaled_frame s fr
  by_cases pos : 0 < x
  · obtain ⟨L,bound,pass⟩ := left pos
    obtain ⟨t,j,cost,work,cnt⟩ := pass k hk u su
    have ret : Eval H W (.op (.literal 10 0)) t (write t 10 0) 1 :=
      .op (.literal reg (reg.down (j:=0) (by decide)).data)
    exact ⟨_,_,by omega,ev.seq (.thenPos reg (by omega) (work.seq ret) reg
      (by simp)),counts_scratch cnt⟩
  · obtain ⟨L,bound,pass⟩ := right (by omega)
    obtain ⟨t,j,cost,work,cnt⟩ := pass k hk u su
    exact ⟨_,_,by omega,ev.seq (.elseNonpos reg (by omega) work),cnt⟩

private theorem select_small {yes : Cmd} (high : 256*2^n ≤ H) (bits : n+β+30 ≤ W)
    (left : 242257*n < 1000000*β → ∃ L, 8+L ≤ T ∧ Pass yes L H W β f g)
    (right : 1000000*β ≤ 242257*n → ∃ L, 6+L ≤ T ∧ Pass Radix.code L H W β f g) :
    Pass (choose smallTest yes Radix.code) T H W β f g := by
  apply select_pass (U:=5) (x:=↑(1000000*β : Nat) - ↑(242257*n : Nat)) high (by omega)
  · intro m sz bb
    obtain ⟨t,ev,eq,fr⟩ := small_eval sz bb high bits
    exact ⟨t,5,Nat.le_refl _,ev,eq,fr⟩
  · exact fun p => left (by omega)
  · exact fun p => right (by omega)

theorem small_pass (D : Nat) (c : Cmd) (small : 1000000*β ≤ 242257*n) :
    Pass (code D c) (Radix.passCost n β+6) (256*2^n) (smallWidth n β) β f g := by
  apply select_small (Nat.le_refl _) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  · intro p; omega
  · intro _
    exact ⟨_,by omega,Radix.radix_pass (Nat.le_refl _)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))⟩

theorem large_pass (high : 256*2^n ≤ H) (bits : 2*n+4*β+30+(n+β+2)^D ≤ W)
    (large : 242257*n < 1000000*β)
    (fast : (n+β+2)^D < 2^n → Pass c T H W β f g)
    (direct : 2^n ≤ (n+β+2)^D → Walk.walkBound n ≤ T) :
    Pass (code D c) (T+4*n+D+36) H W β f g := by
  apply select_small high (by omega)
  · intro _
    refine ⟨T+4*n+D+28,by omega,?_⟩
    apply select_pass (U:=4*n+D+20) (x:=↑(2^n : Nat) - ↑((n+β+2)^D : Nat)) high (by omega)
    · exact fun _ sz bb => wide_eval D sz bb high (by omega)
    · exact fun p => ⟨T,by omega,fast (by omega)⟩
    · intro p
      have le := direct (by omega)
      exact ⟨_,by omega,Walk.direct_pass high (by omega)⟩
  · intro p; omega

end MSSC.RAM.Flow.Hybrid
