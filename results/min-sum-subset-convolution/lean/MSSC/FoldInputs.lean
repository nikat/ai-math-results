import MSSC.FoldPad
import MSSC.SliceCore

/-! Extend both cyclic input arrays to rectangular grids while retaining
the buffer pointers and depth required by the factorization. -/
namespace MSSC.RAM.Flow.FoldK
open SliceK

private def setupPad (reg : Nat) : Cmd :=
  .seq (.op (.add 10 reg 2))
  (.seq (.op (.add 11 47 2))
  (.seq (.op (.add 12 46 2)) pad))

def pads : Cmd := .seq (setupPad 26) (setupPad 28)

private theorem setupPad_eval {reg s Q r d H W : Nat} {m : Mem} {f : Fin Q → Int}
    (small : reg < 64) (lo : 64 ≤ s) (last : Addr H W (s+r^d))
    (z : m 2 = 0) (o : m 3 = 1) (base : m reg = s)
    (len : m 46 = Q) (size : m 47 = ↑(r^d : Nat)) (fits : Q ≤ r^d)
    (src : ∀ i : Fin Q, m (s+i.val) = f i) :
    ∃ t, Eval H W (setupPad reg) m t (5*(r^d-Q)+6) ∧
      Tape s (r^d) (fun i => if h : i < Q then f ⟨i,h⟩ else 0) t ∧
      (∀ j, j < 10 ∨ 12 < j → j < s ∨ s+r^d ≤ j → t j = m j) := by
  have addr (i : Nat) (le : i < 64) : Addr H W i := last.down (by omega)
  have ptr : Addr H W s := last.down (by omega)
  have cnt : Addr H W (r^d) := last.down (by omega)
  have modulus : Addr H W Q := cnt.down fits
  let m₁ := write m 10 s
  let m₂ := write m₁ 11 (r^d : Nat)
  let m₃ := write m₂ 12 Q
  have e₁ := Eval.binary .add (m:=m) (addr 10 (by decide)) (addr reg small)
    (addr 2 (by decide)) ptr.data (by simp [Bin.apply, base, z])
  have e₂ := Eval.binary .add (m:=m₁) (addr 11 (by decide)) (addr 47 (by decide))
    (addr 2 (by decide)) cnt.data (by simp [Bin.apply, m₁, write, size, z])
  have e₃ := Eval.binary .add (m:=m₂) (addr 12 (by decide)) (addr 46 (by decide))
    (addr 2 (by decide)) modulus.data (by simp [Bin.apply, m₂, m₁, write, len, z])
  have same (j : Nat) (safe : j < 10 ∨ 12 < j) : m₃ j = m j := by
    simp [m₃, m₂, m₁, write, show j ≠ 10 by omega, show j ≠ 11 by omega, show j ≠ 12 by omega]
  obtain ⟨t, run, tape, frame⟩ := pad_eval (m:=m₃)
    ((same 2 (by decide)).trans z) ((same 3 (by decide)).trans o)
    (by simp [m₃, m₂, m₁, write]) (by simp [m₃, m₂, write]) (write_same ..)
    fits lo last (fun i => (same _ (by omega)).trans (src i))
  rw [show 5*(r^d-Q)+6 = 1+(1+(1+(5*(r^d-Q)+3))) by omega]
  exact ⟨t, e₁.seq (e₂.seq (e₃.seq run)), tape,
    fun j safe away => (frame j (by omega) (by omega) (by omega)).trans (same j safe)⟩

theorem pads_eval {a b c e R r d Q H W : Nat} {m : Mem} {f g : Fin Q → Int}
    (free : Quartet H W a b c e R) (cap : r^d ≤ R) (args : Inputs a b c e d m)
    (len : m 46 = Q) (size : m 47 = ↑(r^d : Nat)) (fits : Q ≤ r^d)
    (src : ∀ i : Fin Q, m (a+i.val) = f i) (other : ∀ i : Fin Q, m (c+i.val) = g i) :
    ∃ t, Eval H W pads m t (10*(r^d-Q)+12) ∧
      Tape a (r^d) (fun i => if h : i < Q then f ⟨i,h⟩ else 0) t ∧
      Tape c (r^d) (fun i => if h : i < Q then g ⟨i,h⟩ else 0) t ∧
      Inputs a b c e d t ∧ Kept a b c e R m t := by
  obtain ⟨z, o, sa, sb, sc, se, depth⟩ := args
  have lo := free.left.src
  have hi := free.right.src
  have sep := (free.across a c (.inl rfl) (.inl rfl)).sep
  obtain ⟨u, first, left, save⟩ := setupPad_eval (reg:=26) (by decide) lo
    (free.left.last.down (by omega)) z o sa len size fits src
  have low (j : Nat) (safe : j < 10 ∨ 12 < j) (small : j < 64) : u j = m j :=
    save j safe (by omega)
  obtain ⟨t, second, right, keep⟩ := setupPad_eval (reg:=28) (by decide) hi
    (free.right.last.down (by omega))
    ((low 2 (by decide) (by decide)).trans z) ((low 3 (by decide) (by decide)).trans o)
    ((low 28 (by decide) (by decide)).trans sc) ((low 46 (by decide) (by decide)).trans len)
    ((low 47 (by decide) (by decide)).trans size) fits
    (fun i => (save _ (by omega) (by omega)).trans (other i))
  have header (j : Nat) (safe : j < 10 ∨ 12 < j) (small : j < 64) : t j = m j :=
    (keep j safe (by omega)).trans (low j safe small)
  rw [show 10*(r^d-Q)+12 = (5*(r^d-Q)+6)+(5*(r^d-Q)+6) by omega]
  refine ⟨t, first.seq second, ?_, right, ?_, ?_⟩
  · intro i lt
    exact (keep _ (by omega) (by omega)).trans (left i lt)
  · exact ⟨(header 2 (by decide) (by decide)).trans z,
      (header 3 (by decide) (by decide)).trans o,
      (header 26 (by decide) (by decide)).trans sa,
      (header 27 (by decide) (by decide)).trans sb,
      (header 28 (by decide) (by decide)).trans sc,
      (header 30 (by decide) (by decide)).trans se,
      (header 29 (by decide) (by decide)).trans depth⟩
  · intro j safe away
    obtain ⟨out, _, out', _⟩ := away
    exact (keep j (by omega) (by omega)).trans (save j (by omega) (by omega))

end MSSC.RAM.Flow.FoldK
