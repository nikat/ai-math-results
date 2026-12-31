import MSSC.PackRebase

/-! Relocation preserves every arithmetic operand and memory value.
An indirect instruction uses at most six steps after relocation. -/
namespace MSSC.Edition2.Rebase
open RAM RAM.Flow

def atomic (b : Nat) : Op → Cmd
  | .literal i x => .op (.literal (b+i) x)
  | .add i j k => .op (.add (b+i) (b+j) (b+k))
  | .sub i j k => .op (.sub (b+i) (b+j) (b+k))
  | .mul i j k => .op (.mul (b+i) (b+j) (b+k))
  | .div i j k => .op (.div (b+i) (b+j) (b+k))
  | .load i j => .seq (pointer b j) (.op (.load (b+i) (b-2)))
  | .store i j => .seq (pointer b i) (.op (.store (b-2) (b+j)))
  | .jumpLE _ _ | .stop => .skip

variable {b W H i j : Nat} {m u v t : Mem}

theorem binary (op : Bin) (b i j k : Nat) :
    atomic b (op.op i j k) = .op (op.op (b+i) (b+j) (b+k)) := by cases op <;> rfl

theorem atomic_eval {o : Op} (hb : 2 ≤ b) (h : Single H W o m t) (same : matchesAt b m u) :
    ∃ v k, k ≤ 6 ∧ Eval (b+H) (widths W b) (atomic b o) u v k ∧
      protectedAt b u v ∧ matchesAt b t v := by
  have dst : Addr (b+H) (widths W b) (b-2) :=
    reg_room (by unfold widths;omega) (by omega)
  have le : W ≤ widths W b := by unfold widths;omega
  cases h with
  | literal a d =>
    exact ⟨_,1,by decide,.op (.literal (room a b) (d.mono le)),
      (stay b u).write _ (by omega),same.update _ _⟩
  | @binary op m i j k a c e d =>
    rw [binary]
    have val : Data (widths W b) (op.apply (u (b+j)) (u (b+k))) := by
      rw [same j,same k]; exact d.mono le
    refine ⟨_,1,by decide,.op (.binary op (room a b) (room c b) (room e b) val),
      (stay b u).write _ (by omega),?_⟩
    rw [same j,same k]
    exact same.update _ _
  | @load m i j a reg ptr d =>
    obtain ⟨v,k,small,run,keep,eq,pos⟩ := pointer_eval hb reg ptr same
    have whereAt : Addr (b+H) (widths W b) (v (b-2)).toNat := by
      rw [pos]; exact room ptr b
    have data : Data (widths W b) (v (v (b-2)).toNat) := by
      rw [pos,eq]; exact d.mono le
    refine ⟨_,k+1,by omega,run.seq (.op (.load (room a b) dst whereAt data)),
      keep.write _ (by omega),?_⟩
    rw [pos,eq]
    exact eq.update _ _
  | @store m i j reg src ptr d =>
    obtain ⟨v,k,small,run,keep,eq,pos⟩ := pointer_eval hb reg ptr same
    have whereAt : Addr (b+H) (widths W b) (v (b-2)).toNat := by
      rw [pos]; exact room ptr b
    have data : Data (widths W b) (v (b+j)) := by rw [eq]; exact d.mono le
    refine ⟨_,k+1,by omega,run.seq (.op (.store dst (room src b) whereAt data)),
      keep.write _ (by omega),?_⟩
    rw [pos,eq]
    exact eq.update _ _

end MSSC.Edition2.Rebase
