import MSSC.CyclicWidth
import MSSC.SliceState

/-! A contiguous zero fill for scatter initialization and for extending
a cyclic input to the full rectangular grid. -/
namespace MSSC.RAM.Flow.FoldK

def clear : Cmd :=
  .loop 11 2 (.seq (.op (.store 10 2))
    (.seq (.op (.add 10 10 3)) (.op (.sub 11 11 3))))

theorem clear_eval {y N H W : Nat} {m : Mem} (z : m 2 = 0) (o : m 3 = 1)
    (base : m 10 = y) (size : m 11 = N) (lo : 64 ≤ y) (end1 : Addr H W (y+N)) :
    ∃ t, Eval H W clear m t (5*N+1) ∧ (∀ i, i < N → t (y+i) = 0) ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j < y ∨ y+N ≤ j → t j = m j) := by
  induction N generalizing y m with
  | zero =>
    exact ⟨m, .done (end1.down (by omega)) (by omega), fun _ h => by omega, fun _ _ _ _ => rfl⟩
  | succ N ih =>
    have r₂ : Addr H W 2 := end1.down (by omega)
    have r₃ : Addr H W 3 := end1.down (by omega)
    have r₁₀ : Addr H W 10 := end1.down (by omega)
    have r₁₁ : Addr H W 11 := end1.down (by omega)
    have dst : Addr H W y := end1.down (by omega)
    have next : Addr H W (y+1) := end1.down (by omega)
    have cnt : Addr H W N := end1.down (by omega)
    let a := write m y 0
    let b := write a 10 (y+1 : Nat)
    let c := write b 11 N
    have zero : Data W 0 := (end1.down (j:=0) (by omega)).data
    have e₁ := Eval.store r₁₀ r₂ dst zero base z
    have e₂ := Eval.binary .add (m:=a) r₁₀ r₁₀ r₃ next.data (by
      simp [Bin.apply, a, write, show 10 ≠ y by omega, show 3 ≠ y by omega, base, o])
    have e₃ := Eval.binary .sub (m:=b) r₁₁ r₁₁ r₃ cnt.data (by
      simp [Bin.apply, b, a, write, show 11 ≠ y by omega, show 3 ≠ y by omega, size, o])
    have keep (j : Nat) (h₁ : j ≠ 10) (h₂ : j ≠ 11) (h₃ : j ≠ y) : c j = m j := by
      simp [c, b, a, write, h₁, h₂, h₃]
    have cz := (keep 2 (by decide) (by decide) (by omega)).trans z
    have co := (keep 3 (by decide) (by decide) (by omega)).trans o
    obtain ⟨t, rest, fill, same⟩ := ih (y:=y+1) cz co (by simp [c, b, write])
      (write_same ..) (by omega) (end1.down (by omega))
    rw [show 5*(N+1)+1 = 1+(1+(1+1))+1+(5*N+1) by omega]
    refine ⟨t, .again r₁₁ (by omega) (e₁.seq (e₂.seq e₃)) r₂ (Int.le_of_eq cz) rest, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, same y (by omega) (by omega) (by omega)]
        simp [c, b, a, write, show y ≠ 11 by omega, show y ≠ 10 by omega]
      | succ i =>
        rw [show y+(i+1) = y+1+i by omega]
        exact fill i (by omega)
    · intro j h₁ h₂ away
      exact (same j h₁ h₂ (by omega)).trans (keep j h₁ h₂ (by omega))

def pad : Cmd :=
  .seq (.op (.add 10 10 12)) (.seq (.op (.sub 11 11 12)) clear)

theorem pad_eval {s Q r d H W : Nat} {m : Mem} {f : Fin Q → Int}
    (z : m 2 = 0) (o : m 3 = 1) (base : m 10 = s) (size : m 11 = ↑(r^d : Nat))
    (len : m 12 = Q) (cap : Q ≤ r^d) (lo : 64 ≤ s) (end1 : Addr H W (s+r^d))
    (src : ∀ i : Fin Q, m (s+i.val) = f i) :
    ∃ t, Eval H W pad m t (5*(r^d-Q)+3) ∧
      SliceK.Tape s (r^d) (fun i => if h : i < Q then f ⟨i,h⟩ else 0) t ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j < s+Q ∨ s+r^d ≤ j → t j = m j) := by
  have r₁₀ : Addr H W 10 := end1.down (by omega)
  have r₁₁ : Addr H W 11 := end1.down (by omega)
  have r₁₂ : Addr H W 12 := end1.down (by omega)
  have dst : Addr H W (s+Q) := end1.down (by omega)
  have cnt : Addr H W (r^d-Q) := end1.down (by omega)
  let a := write m 10 (s+Q : Nat)
  let b := write a 11 (r^d-Q : Nat)
  have e₁ := Eval.binary .add (m:=m) r₁₀ r₁₀ r₁₂ dst.data (by
    rw [Bin.apply, base, len, Int.natCast_add])
  have e₂ := Eval.binary .sub (m:=a) r₁₁ r₁₁ r₁₂ cnt.data (by
    simp [a, write, Bin.apply, size, len, Int.natCast_sub cap])
  obtain ⟨t, run, fill, same⟩ := clear_eval (m:=b) (y:=s+Q) (N:=r^d-Q)
    (by simp [b, a, write, z]) (by simp [b, a, write, o]) (by simp [b, a, write])
    (write_same ..) (by omega) (end1.down (by omega))
  have kept (j : Nat) (h₁ : j ≠ 10) (h₂ : j ≠ 11) (away : j < s+Q ∨ s+r^d ≤ j) :
      t j = m j := by
    rw [same j h₁ h₂ (by omega)]
    simp [b, a, write, h₁, h₂]
  rw [show 5*(r^d-Q)+3 = 1+(1+(5*(r^d-Q)+1)) by omega]
  refine ⟨t, e₁.seq (e₂.seq run), ?_, kept⟩
  intro i hi
  dsimp only
  split
  next h =>
    rw [kept _ (by omega) (by omega) (by omega)]
    exact src ⟨i,h⟩
  next =>
    rw [show s+i = s+Q+(i-Q) by omega]
    exact fill (i-Q) (by omega)

theorem input_at {s Q r d : Nat} {m : Mem} {f : Fin Q → Int}
    (tape : SliceK.Tape s (r^d) (fun i => if h : i < Q then f ⟨i,h⟩ else 0) m)
    (x : Kron.Word r d) :
    m (s+(Kron.index x).val) = Kron.read r d (Cyclic.input r d f) x := by
  rw [Cyclic.input, Kron.read_columns, Cyclic.padded]
  exact tape _ (Kron.index x).isLt

end MSSC.RAM.Flow.FoldK
