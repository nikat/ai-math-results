import MSSC.ScoreBody
import MSSC.ScoreTrial
import MSSC.ScoreWidths

/-! Implement the exact capped scorer from per-pool RAM readers.
The denominator, the capacity multiplier and the genuine capacity
sit immediately below the shared source. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

def command (c : Cmd) (reader : Nat → Cmd) (j : Nat) :=
  Cmd.seq beginTrial (body c reader j)

def inputs (d i : Nat) := i = 49 ∨ i = 60 ∨ i = 61 ∨ i = 58 ∨
  i = d-4 ∨ i = d-5 ∨ i = d-6

structure Header (m : Mem) (d D A M u Q G : Nat) : Prop where
  ptr : m 49 = d
  scale : m 61 = M
  factor : m 58 = u
  modulus : m 60 = Q
  denom : m (d-4) = D
  allow : m (d-5) = A
  cap : m (d-6) = G

structure Safe (D A M u Q H W d : Nat) (g P : Pool) (ps : List Pool) : Prop where
  far : Addr H W d
  low : 100 ≤ d
  denom : Data W (D : Int)
  allow : Data W (A : Int)
  size : Data W (g.cap : Int)
  product : Data W (Q : Int)
  total : Data W ↑(sum D Q (g::P::ps))
  scale : Data W ↑(M*u : Nat)
  numerator : Data W ↑(M*u*count Q P : Nat)
  ceiling : Data W ↑(A*P.cap : Nat)

theorem trial_eval (first : M*u*count (Q*p) P ≤ A*P.cap →
    Reader (.seq reload c) false g (Q*p) H W (T+3) R s)
    (jobs : Readers reader (Q*p) H W T R s (P::ps))
    (clean : Quiet R) (entry : Anchor R s m) (z : m 2 = 0) (one : m 3 = 1) (key : m 51 = p)
    (h : Header m d D A M u Q g.cap) (safe : Safe D A M u (Q*p) H W d g P ps) :
    ∃ t l, l ≤ 9+price ps.length T ∧ Eval H W (command c reader ps.length) m t l ∧
      t 54 = Exact.score (capped D A (M*u) Q g P ps p) ∧
      Data W (Exact.score (capped D A (M*u) Q g P ps p)) ∧
      (∀ j, 50 ≤ j → j ≤ 53 → t j = m j) ∧ Anchor R s t := by
  obtain ⟨v,ev,dd,aa,_,prod,acc,fr⟩ :=
    beginTrial_eval z one h.ptr h.modulus key h.denom h.allow h.cap safe.far safe.low
      safe.denom safe.allow safe.size safe.product
  have same (i : Nat) (hi : i = 2 ∨ i = 3 ∨ 50 ≤ i ∧ i ≤ 53 ∨ 56 ≤ i ∧ i ≤ 61) :=
    fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have init : Anchor R s v := by
    intro i hi
    have := clean i hi
    exact (fr i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (entry _ hi)
  have regs := safe.far.down (j:=79) (Nat.le_trans (by decide) safe.low)
  obtain ⟨t,l,time,run,out,keep⟩ := body_eval first jobs clean init
    ((same 2 (by decide)).trans z) ((same 3 (by decide)).trans one) prod dd acc
    ((same 61 (by decide)).trans h.scale) ((same 58 (by decide)).trans h.factor) aa
    regs safe.denom safe.total safe.scale safe.numerator safe.ceiling
  rw [← result_eq]
  exact ⟨_,_,Nat.add_le_add_left time _,ev.seq run,out,result_fits regs safe.total,
    fun i hi top => (keep i (by unfold kept; omega)).trans (same _ (by omega)),init.after keep⟩

theorem scorer (clean : Quiet R) (need : ∀ i, inputs d i → R i)
    (h : Header s d D A M u Q g.cap)
    (valid : ∀ p, 0 < p → p ≤ N → Safe D A M u (Q*p) H W d g P ps)
    (first : ∀ p, 0 < p → p ≤ N → M*u*count (Q*p) P ≤ A*P.cap → Reader c true g (Q*p) H W T R s)
    (jobs : ∀ p, 0 < p → p ≤ N → Readers reader (Q*p) H W T R s (P::ps)) :
    Exact.Scorer (command c reader ps.length) (capped D A (M*u) Q g P ps)
      N H W (9+price ps.length T) R s := by
  intro p pos le m z one key fr
  have entry : Anchor R s m := by
    intro i hi
    have := clean i hi
    exact fr i hi (by omega) (by omega) (by omega)
  have same (i : Nat) (hi : inputs d i) := entry i (need _ hi)
  have head : Header m d D A M u Q g.cap :=
    ⟨(same 49 (by unfold inputs; omega)).trans h.ptr,
      (same 61 (by unfold inputs; omega)).trans h.scale,
      (same 58 (by unfold inputs; omega)).trans h.factor,
      (same 60 (by unfold inputs; omega)).trans h.modulus,
      (same (d-4) (by unfold inputs; omega)).trans h.denom,
      (same (d-5) (by unfold inputs; omega)).trans h.allow,
      (same (d-6) (by unfold inputs; omega)).trans h.cap⟩
  obtain ⟨t,l,time,ev,out,fit,keep,anchor⟩ :=
    trial_eval (fun ok => (first p pos le ok).restart clean h.ptr h.cap
      (need _ (by unfold inputs; omega)) (need _ (by unfold inputs; omega))
      (valid p pos le).low (valid p pos le).far (valid p pos le).size) (jobs p pos le) clean entry z one key head (valid p pos le)
  exact ⟨_,_,time,ev,out,fit,keep,fun i hi _ _ _ => anchor i hi⟩

end MSSC.RAM.Flow.ScoreK
