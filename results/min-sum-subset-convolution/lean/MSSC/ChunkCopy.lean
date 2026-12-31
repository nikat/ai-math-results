import MSSC.StageCopy

/-! Copy the positive records into a fresh join workspace. A positive record
uses three natural words, so the ordinary tape copy also preserves its raw
record interpretation. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering CellSumK

variable {n H W a b w : Nat} {m : Mem} (pay : Join.Label n → Nat) (ls : List (Join.Label n))

private def tripleWords :=
  ls.flatMap fun l => [cellIndex l, 0, pay l]

private theorem tripleWords_length : (tripleWords pay ls).length = 3*ls.length := by
  induction ls with
  | nil => simp [tripleWords]
  | cons l ls ih =>
    change ([cellIndex l,0,pay l] ++ tripleWords pay ls).length = _
    simp only [List.length_append,ih,List.length_cons,List.length_nil]
    omega

private theorem tripleWords_iff :
    QuotaK.Tape m a (tripleWords pay ls) ↔
      OrderK.Raw m a (ls.map fun l => (cellIndex l,0,(pay l : Int))) := by
  induction ls generalizing a with
  | nil => exact Iff.rfl
  | cons l ls ih =>
    change (m a = ↑(cellIndex l) ∧ m (a+1) = ↑(0 : Nat) ∧ m (a+2) = ↑(pay l) ∧
      QuotaK.Tape m (a+3) (tripleWords pay ls)) ↔ _
    rw [ih]
    rfl

private theorem tripleWords_fit (large : 2*n ≤ w) (bits : w+2 ≤ W)
    (bound : ∀ l ∈ ls, pay l ≤ 2^w) : ∀ v ∈ tripleWords pay ls, Data W (v : Int) := by
  intro v hv
  obtain ⟨l,hl,hv⟩ := List.mem_flatMap.mp hv
  apply ShiftK.fit bits
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact Nat.le_trans (Nat.le_of_lt (cellIndex_lt l)) (Nat.pow_le_pow_right (by decide) large)
  · exact Nat.zero_le _
  · exact bound l hl

theorem copy_eval (zero : m 2 = 0) (one : m 3 = 1) (src : m 24 = a)
    (rem : m 25 = ↑(3*ls.length : Nat)) (dst : m 28 = b)
    (read : OrderK.Raw m a (ls.map fun l => (cellIndex l,0,(pay l : Int))))
    (large : 2*n ≤ w) (bits : w+2 ≤ W) (bound : ∀ l ∈ ls, pay l ≤ 2^w)
    (lo : 80 ≤ a) (sep : a+3*ls.length ≤ b) (far : Addr H W (b+3*ls.length)) :
    ∃ t, Eval H W StageK.copy m t (21*ls.length+1) ∧ t 28 = ↑(b+3*ls.length : Nat) ∧
      OrderK.Raw t b (ls.map fun l => (cellIndex l,0,(pay l : Int))) ∧
      (∀ j, StageK.copySafe j → j < b ∨ b+3*ls.length ≤ j → t j = m j) := by
  have card := tripleWords_length pay ls
  obtain ⟨t,run,_,_,stop,raw,keep⟩ := StageK.copy_eval zero one src
    (by rw [card]; exact rem) dst ((tripleWords_iff pay ls).mpr read)
    (tripleWords_fit pay ls large bits bound) lo (by rwa [card]) (by rwa [card])
  rw [card,← Nat.mul_assoc] at run
  rw [card] at stop keep
  exact ⟨_,run,stop,(tripleWords_iff pay ls).mp raw,keep⟩

end MSSC.RAM.Flow.ChunkK
