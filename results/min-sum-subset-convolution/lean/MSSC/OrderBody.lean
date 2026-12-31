import MSSC.OrderRead
import MSSC.OrderWrite
import MSSC.OrderState

/-! A cursor advances by two cells on acceptance and stays in place
on rejection. No rejected record overwrites an output cell. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W K w D v r a b c j i k N : Nat} {m t : Mem} {xs ys : List Entry}

def body := Cmd.seq read emit

def takeBit (D v K : Nat) := if K/D%2 = v then 1 else 0

theorem body_eval {val : Int} (h : Control m D v a b (r+1))
    (keyIn : m a = K) (value : m (a+1) = val)
    (pos : 0 < D) (small : v ≤ 1) (lo : 80 ≤ a) (hi : 80 ≤ b)
    (last : Addr H W (a+2*(r+1))) (far : Addr H W (b+2))
    (bound : K ≤ 2^w) (payload : val.natAbs ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t l, l = 13+5*takeBit D v K ∧ Eval H W body m t l ∧
      Control t D v (a+2) (b+2*takeBit D v K) r ∧
      (K/D%2 = v → t b = K ∧ t (b+1) = val) ∧ Keep b (takeBit D v K) m t := by
  obtain ⟨s,ev,ptr,key,val',test,fr⟩ := read_eval h.src keyIn value h.one h.two h.divisor
    h.want pos small lo (last.down (by omega)) bound payload bits
  have same (j : Nat) (hj : j < 10 ∨ 11 ≤ j ∧ j ≤ 12) := fr j (by omega) (by omega)
  obtain ⟨t,l,cost,run,dst,rem,write,keep⟩ := emit_eval
    ((same _ (by decide)).trans h.dst) key val'
    ((same _ (by decide)).trans h.zero) ((same _ (by decide)).trans h.one)
    ((same _ (by decide)).trans h.rem) hi far (last.down (by omega)) bound payload bits
  have fixed (j : Nat) (hj : j < 10) : t j = m j :=
    (keep j (by omega) (by omega) (by intro; omega)).trans (same _ (by omega))
  have next := (keep 10 (by decide) (by decide) (by intro; omega)).trans ptr
  have offset : (if 0 < s 15 then 2 else 0 : Nat) = 2*takeBit D v K := by
    by_cases eq : K/D%2 = v <;> simp [test,takeBit,eq]
  rw [offset] at dst
  refine ⟨_,_,by
    rw [cost,readCost]; by_cases e : K/D%2 = v <;> simp [test,takeBit,e],ev.seq run,⟨(fixed _ (by decide)).trans h.zero,
    (fixed _ (by decide)).trans h.one,(fixed _ (by decide)).trans h.two,
    (fixed _ (by decide)).trans h.divisor,(fixed _ (by decide)).trans h.want,next,dst,rem⟩,
    fun e => write (test.mpr e),?_⟩
  intro j hj away
  apply Eq.trans (keep _ (by omega) (by omega) ?_) (fr j (by omega) (by omega))
  intro e
  rw [takeBit,ite_eq_left (test.mp e)] at away
  omega

end MSSC.RAM.Flow.OrderK
