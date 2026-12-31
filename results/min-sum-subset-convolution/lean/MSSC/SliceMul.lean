import MSSC.SliceState
import MSSC.KronWidth

/-! Multiply two disjoint arrays in place, overwriting the left array.
Both array orders are allowed. The right array remains unchanged. -/
namespace MSSC.RAM.Flow.SliceK

private def mulStep : Cmd :=
  .seq (.op (.load 13 10))
  (.seq (.op (.load 14 11))
  (.seq (.op (.mul 15 13 14))
  (.seq (.op (.store 10 15))
  (.seq (.op (.add 10 10 3))
  (.seq (.op (.add 11 11 3))
        (.op (.sub 12 12 3)))))))

def pointwise : Cmd := .loop 12 2 mulStep

private theorem mulStep_eval {s d N H W : Nat} {m : Mem} {x y : Int}
    (one : m 3 = 1) (base : m 10 = s) (other : m 11 = d) (len : m 12 = ↑(N+1 : Nat))
    (lo : 64 ≤ s) (hi : 64 ≤ d) (end1 : Addr H W (s+(N+1))) (end2 : Addr H W (d+(N+1)))
    (left : m s = x) (right : m d = y) (hx : Data W x) (hy : Data W y) (prod : Data W (x*y)) :
    ∃ t, Eval H W mulStep m t 7 ∧ t s = x*y ∧
      t 10 = ↑(s+1 : Nat) ∧ t 11 = ↑(d+1 : Nat) ∧ t 12 = N ∧
      (∀ j, j < 10 ∨ 15 < j → j ≠ s → t j = m j) := by
  have r₃ : Addr H W 3 := end1.down (by omega)
  have r₁₀ : Addr H W 10 := end1.down (by omega)
  have r₁₁ : Addr H W 11 := end1.down (by omega)
  have r₁₂ : Addr H W 12 := end1.down (by omega)
  have r₁₃ : Addr H W 13 := end1.down (by omega)
  have r₁₄ : Addr H W 14 := end1.down (by omega)
  have r₁₅ : Addr H W 15 := end1.down (by omega)
  have src : Addr H W s := end1.down (by omega)
  have rhs : Addr H W d := end2.down (by omega)
  have src' : Addr H W (s+1) := end1.down (by omega)
  have rhs' : Addr H W (d+1) := end2.down (by omega)
  have cnt : Addr H W N := end1.down (by omega)
  let s₁ := write m 13 x
  let s₂ := write s₁ 14 y
  let s₃ := write s₂ 15 (x*y)
  let s₄ := write s₃ s (x*y)
  let s₅ := write s₄ 10 (s+1 : Nat)
  let s₆ := write s₅ 11 (d+1 : Nat)
  have e₁ := Eval.load r₁₃ r₁₀ src hx base left
  have e₂ := Eval.load (m:=s₁) r₁₄ r₁₁ rhs hy (by simp [s₁,write,other])
    (by simp [s₁,write,show d ≠ 13 by omega,right])
  have e₃ := Eval.binary .mul (m:=s₂) r₁₅ r₁₃ r₁₄ prod (by simp [Bin.apply,s₂,s₁,write])
  have e₄ := Eval.store (m:=s₃) r₁₀ r₁₅ src prod
    (by simp [s₃,s₂,s₁,write,base]) (write_same ..)
  have keep (j : Nat) (hj : j ≤ 12) : s₄ j = m j := by
    simp [s₄,s₃,s₂,s₁,write,show j ≠ s by omega,show j ≠ 13 by omega,
      show j ≠ 14 by omega,show j ≠ 15 by omega]
  have e₅ := Eval.binary .add (m:=s₄) r₁₀ r₁₀ r₃ src'.data
    (by simp [Bin.apply,keep 10 (by decide),keep 3 (by decide),base,one])
  have e₆ := Eval.binary .add (m:=s₅) r₁₁ r₁₁ r₃ rhs'.data
    (by simp [Bin.apply,s₅,write,keep 11 (by decide),keep 3 (by decide),other,one])
  have e₇ := Eval.binary .sub (m:=s₆) r₁₂ r₁₂ r₃ cnt.data
    (by simp [Bin.apply,s₆,s₅,write,keep 12 (by decide),keep 3 (by decide),len,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),?_,?_,?_,write_same ..,?_⟩
  · simp [s₆,s₅,s₄,write,show s ≠ 10 by omega,show s ≠ 11 by omega,show s ≠ 12 by omega]
  · simp [s₆,s₅,write]
  · simp [s₆,write]
  · intro j hj ne
    simp [s₆,s₅,s₄,s₃,s₂,s₁,write,ne,show j ≠ 10 by omega,show j ≠ 11 by omega,
      show j ≠ 12 by omega,show j ≠ 13 by omega,show j ≠ 14 by omega,show j ≠ 15 by omega]

theorem pointwise_eval {s d N H W u v : Nat} {m : Mem} {f g : Nat → Int}
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 10 = s) (other : m 11 = d)
    (len : m 12 = N) (lo : 64 ≤ s) (hi : 64 ≤ d) (sep : s+N ≤ d ∨ d+N ≤ s)
    (end1 : Addr H W (s+N)) (end2 : Addr H W (d+N)) (left : Tape s N f m) (right : Tape d N g m)
    (hf : ∀ i, i < N → (f i).natAbs ≤ 2^u) (hg : ∀ i, i < N → (g i).natAbs ≤ 2^v)
    (bits : u+v+2 ≤ W) :
    ∃ t, Eval H W pointwise m t (9*N+1) ∧ Tape s N (fun j => f j*g j) t ∧
      (∀ j, j < 10 ∨ 15 < j → j < s ∨ s+N ≤ j → t j = m j) := by
  induction N generalizing s d m f g with
  | zero =>
    exact ⟨m,.done (end1.down (by omega)) (by omega),fun _ h => by omega,fun _ _ _ => rfl⟩
  | succ N ih =>
    have x := hf 0 (by omega)
    have y := hg 0 (by omega)
    have prod : (f 0 * g 0).natAbs ≤ 2^(u+v) := by
      rw [Int.natAbs_mul,Nat.pow_add]
      exact Nat.mul_le_mul x y
    obtain ⟨a,step,first,src,dst,cnt,keep⟩ := mulStep_eval one base other len lo hi end1 end2
      (left 0 (by omega)) (right 0 (by omega))
      (Nat.le_trans (Kron.width_of_pow x) (by omega)) (Nat.le_trans (Kron.width_of_pow y) (by omega))
      (Nat.le_trans (Kron.width_of_pow prod) bits)
    have az := (keep 2 (by decide) (by omega)).trans zero
    have ao := (keep 3 (by decide) (by omega)).trans one
    have restL : Tape (s+1) N (fun i => f (i+1)) a := by
      intro i h
      rw [keep _ (by omega) (by omega),show s+1+i = s+(i+1) by omega]
      exact left _ (by omega)
    have restR : Tape (d+1) N (fun i => g (i+1)) a := by
      intro i h
      rw [keep _ (by omega) (by omega),show d+1+i = d+(i+1) by omega]
      exact right _ (by omega)
    obtain ⟨t,loop,out,frame⟩ := ih az ao src dst cnt (by omega) (by omega) (by omega)
      (end1.down (by omega)) (end2.down (by omega)) restL restR
      (fun i h => hf (i+1) (by omega)) (fun i h => hg (i+1) (by omega))
    refine ⟨t,?_,?_,fun j hj away => (frame j hj (by omega)).trans (keep j hj (by omega))⟩
    · rw [show 9*(N+1)+1 = 1+7+1+(9*N+1) by omega]
      exact .again (end1.down (by omega)) (by omega) step (end1.down (by omega))
        (Int.le_of_eq az) loop
    · intro i hi
      cases i with
      | zero => exact (frame s (by omega) (by omega)).trans first
      | succ i =>
        rw [show s+(i+1) = s+1+i by omega]
        exact out i (by omega)

end MSSC.RAM.Flow.SliceK
