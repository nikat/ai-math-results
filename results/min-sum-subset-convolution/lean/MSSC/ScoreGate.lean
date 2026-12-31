import MSSC.ScoreAcc

/-! Rejection uses the current map alone. An accepted trial adds
the current map and then each later map with the fixed denominator. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

def gate (reader : Nat → Cmd) (j : Nat) :=
  Cmd.seq compareCap (.branch 11 2 reject (.seq weight (tail reader j)))

def selectedValue (x D A M Q : Nat) (P : Pool) (ps : List Pool) : Int :=
  if M * count Q P ≤ A * P.cap then ↑(x+sum D Q (P::ps) : Nat) else -1

theorem gate_eval (jobs : M*u*count Q P ≤ A*P.cap → Readers reader Q H W T R s ps)
    (clean : Quiet R) (entry : Anchor R s m) (z : m 2 = 0) (one : m 3 = 1)
    (modulus : m 46 = Q) (denom : m 63 = D) (acc : m 54 = x)
    (scale : m 61 = M) (factor : m 58 = u) (allow : m 62 = A)
    (cnt : m 27 = ↑(count Q P)) (cap : m 55 = P.cap)
    (regs : Addr H W 79) (dd : Data W (D : Int)) (total : Data W ↑(x+sum D Q (P::ps) : Nat))
    (dm : Data W ↑(M*u : Nat)) (dn : Data W ↑(M*u*count Q P : Nat))
    (da : Data W ↑(A*P.cap : Nat)) :
    ∃ t l, l ≤ ps.length*(T+5)+10 ∧ Eval H W (gate reader ps.length) m t l ∧
      t 54 = selectedValue x D A (M*u) Q P ps ∧ Frame R m t := by
  obtain ⟨v,ev,diff,save⟩ := compareCap_eval scale factor cnt allow cap regs dm dn da
  have fr : Frame R m v := fun i hi => save _ (quiet_reg clean i hi).1
  have reg := regs.down (j:=11) (by decide)
  have zero := (save 2 (by decide)).trans z
  unfold selectedValue
  split
  · next ok =>
    rw [sum_cons,← Nat.add_assoc] at total
    obtain ⟨w,l,time,go,zw,ow,num,keep⟩ :=
      weight_step clean zero ((save 3 (by decide)).trans one) ((save 63 (by decide)).trans denom)
        ((save 55 (by decide)).trans cap) ((save 27 (by decide)).trans cnt)
        ((save 54 (by decide)).trans acc) regs dd (data_le total (Nat.le_add_right ..))
    have both := fr.trans keep
    obtain ⟨t,k,lim,done,_,_,out,last⟩ := tail_eval (jobs ok) clean (entry.after both) zw ow
      ((both 46 (.inr (.inl rfl))).trans modulus) ((both 63 (by unfold kept; omega)).trans denom)
      num regs dd total
    refine ⟨_,_,by omega,ev.seq (.elseNonpos reg (by omega) (go.seq done)),?_,both.trans last⟩
    rw [sum_cons,← Nat.add_assoc]
    exact out
  · next fail =>
    obtain ⟨t,stop,out,keep⟩ := reject_eval (m:=v) regs
    refine ⟨_,_,by omega,ev.seq (.thenPos reg (by omega) stop (regs.down (by decide))
      (Int.le_of_eq ((keep 2 (by decide)).trans zero))),out,?_⟩
    exact fr.trans (fun i hi => keep _ (quiet_reg clean i hi).2.1)

end MSSC.RAM.Flow.ScoreK
