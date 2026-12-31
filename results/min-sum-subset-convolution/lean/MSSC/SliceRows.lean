import MSSC.SliceDot
import MSSC.KronRun
import MSSC.FlowStep

/-! Unroll the rows of a fixed rectangular matrix. Each dot product
reads the same contiguous vector. Its output is stored at the cursor
in register 18, which advances by the stride in register 12. -/
namespace MSSC.RAM.Flow.SliceK

def rows {p : Nat} : {q : Nat} → Kron.Matrix p q → Cmd
  | 0, _ => .skip
  | _+1, M =>
    .seq (dot (M 0))
      (.seq (.op (.store 18 14))
        (.seq (.op (.add 18 18 12)) (rows (fun b => M b.succ))))

private theorem result_data {p k w W : Nat} (x f : Fin p → Int) (hp : p ≤ 2^k)
    (hc : ∀ a, (f a).natAbs ≤ 2^k) (hv : ∀ a, (x a).natAbs ≤ 2^w)
    (bits : 2*k+w+2 ≤ W) :
    Data W (Kron.sigma p (fun a => x a * f a)) := by
  apply Nat.le_trans _ bits
  apply Kron.width_of_pow
  rw [Nat.two_mul, Nat.add_assoc, Nat.pow_add, Nat.pow_add]
  refine Nat.le_trans (Kron.sigma_bound _ _ _ ?_) (Nat.mul_le_mul_right _ hp)
  intro a
  rw [Int.natAbs_mul, Nat.mul_comm]
  exact Nat.mul_le_mul (hc a) (hv a)

theorem rows_exact {p q s d L H W k w : Nat} {m : Mem} (M : Kron.Matrix p q)
    (base : m 10 = s) (dest : m 18 = d) (stride : m 12 = L) (room : 64 ≤ s)
    (out : 64 ≤ d) (last : Addr H W (s+p)) (far : Addr H W (d+q*L))
    (sep : s+p ≤ d ∨ d+q*L ≤ s) (hp : p ≤ 2^k)
    (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ a : Fin p, (m (s+a.val)).natAbs ≤ 2^w)
    (bits : 2*k+w+2 ≤ W) (pos : 0 < L) :
    ∃ t, Eval H W (rows M) m t (q*(6*p+3)) ∧ t 18 = ↑(d+q*L : Nat) ∧
      (∀ b : Fin q, t (d+b.val*L) = Kron.sigma p (fun a => m (s+a.val) * M b a)) ∧
      (∀ j, j < 14 ∨ 18 < j → (∀ b : Fin q, j ≠ d+b.val*L) → t j = m j) := by
  induction q generalizing d m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
    exact ⟨m, .skip _, dest, fun b => Fin.elim0 b, fun _ _ _ => rfl⟩
  | succ q ih =>
    obtain ⟨v, ev, val, fixed⟩ := dot_exact (M 0) base room last hp (hc 0) hv bits
    let z := Kron.sigma p (fun a => m (s+a.val) * M 0 a)
    have fit : Data W z := result_data (fun a : Fin p => m (s+a.val)) _ hp (hc 0) hv bits
    rw [Nat.succ_mul] at far sep
    have reg : Addr H W 18 := far.down (by omega)
    have dst : Addr H W d := far.down (by omega)
    have next : Addr H W (d+L) := far.down (by omega)
    have store := Eval.store reg (reg.down (show 14 ≤ 18 by decide)) dst fit
      ((fixed 18 (by decide)).trans dest) val
    have inc := Eval.binary .add (m:=write v d z) reg reg (reg.down (show 12 ≤ 18 by decide))
      next.data (by
        rw [Bin.apply, write_other (show 18 ≠ d by omega), write_other (show 12 ≠ d by omega),
          fixed 18 (by decide), fixed 12 (by decide), dest, stride, Int.natCast_add])
    let u := write (write v d z) 18 (↑(d+L : Nat))
    have same (j : Nat) (safe : j < 14 ∨ 18 < j) (away : j ≠ d) : u j = m j := by
      rw [show u j = v j by
        unfold u
        rw [write_other (show j ≠ 18 by omega), write_other away]]
      exact fixed j (by omega)
    have src (a : Fin p) : u (s+a.val) = m (s+a.val) :=
      same _ (by omega) (by omega)
    have more : Addr H W (d+L+q*L) := far.down (by omega)
    obtain ⟨t, ev', cursor, vals, kept⟩ := ih (d:=d+L) (m:=u) (fun b => M b.succ)
      ((same 10 (by decide) (by omega)).trans base) (write_same ..)
      ((same 12 (by decide) (by omega)).trans stride) (by omega) more (by omega)
      (fun b => hc b.succ) (fun a => by rw [src]; exact hv a)
    rw [Nat.succ_mul q (6*p+3), Nat.succ_mul q L, show q*(6*p+3)+(6*p+3) =
      (6*p+1)+(1+(1+q*(6*p+3))) by omega]
    refine ⟨t, ev.seq (store.seq (inc.seq ev')), ?_, ?_, ?_⟩
    · rw [cursor, show d+L+q*L = d+(q*L+L) by omega]
    · intro b
      cases b using Fin.cases with
      | zero =>
        rw [Fin.val_zero, Nat.zero_mul, Nat.add_zero, kept d (by omega) (by intro i; omega)]
        unfold u
        rw [write_other (show d ≠ 18 by omega), write_same]
      | succ b =>
        rw [Fin.val_succ, Nat.succ_mul, show d+(b.val*L+L) = d+L+b.val*L by omega, vals]
        simp only [src]
    · intro j safe away
      apply Eq.trans (kept j safe ?_) (same j safe ?_)
      · intro b
        simpa only [Fin.val_succ, Nat.succ_mul, Nat.add_assoc, Nat.add_comm L (b.val*L)] using
          away b.succ
      · simpa using away 0

theorem rows_eval {p q s d L H W k w : Nat} {m : Mem} (M : Kron.Matrix p q)
    (base : m 10 = s) (dest : m 18 = d) (stride : m 12 = L) (room : 64 ≤ s)
    (out : 64 ≤ d) (last : Addr H W (s+p)) (far : Addr H W (d+q*L))
    (sep : s+p ≤ d ∨ d+q*L ≤ s) (hp : p ≤ 2^k)
    (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ a : Fin p, (m (s+a.val)).natAbs ≤ 2^w)
    (bits : 2*k+w+2 ≤ W) (pos : 0 < L) :
    ∃ t l, l ≤ q*(6*p+5) ∧ Eval H W (rows M) m t l ∧
      (∀ b : Fin q, t (d+b.val*L) = Kron.sigma p (fun a => m (s+a.val) * M b a)) ∧
      (∀ j, j < 14 ∨ 18 < j → (∀ b : Fin q, j ≠ d+b.val*L) → t j = m j) := by
  obtain ⟨t, ev, _, vals, kept⟩ :=
    rows_exact M base dest stride room out last far sep hp hc hv bits pos
  exact ⟨t, _, Nat.mul_le_mul_left q (by omega), ev, vals, kept⟩

end MSSC.RAM.Flow.SliceK
