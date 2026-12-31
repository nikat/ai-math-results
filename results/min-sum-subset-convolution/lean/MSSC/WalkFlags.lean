import MSSC.WalkState

/-! A report for one cut changes at most one tag slot. In particular,
it cannot change any minimum, even on ties. -/
namespace MSSC.RAM.Flow.Walk

variable {n β k r : Nat} {f g : Table n} {m t : Mem}

def Marked (β k : Nat) (f g : Table n) (m t : Mem) (r : Nat) :=
  let i := (cut n r).1
  let d := delta β k f g m i (cut n r).2
  ∀ j, j < 10 ∨ 64 ≤ j →
    t j = if d ≤ 1 ∧ j = recordAddr n i.val+1+d.toNat then 1 else m j

theorem Marked.same (h : Marked β k f g m t r) (j : Nat) (hj : Safe n j) : t j = m j := by
  have room := Pack.base_room n
  have lt := (cut n r).1.isLt
  have range : j < 10 ∨ 64 ≤ j := by
    rcases hj with h|⟨i,rfl⟩|h
    · exact .inl h
    · unfold recordAddr; omega
    · omega
  rw [h j range,ite_eq_right]
  intro bad
  rcases hj with low|⟨i,rfl⟩|high <;> unfold recordAddr at * <;> omega

theorem Marked.at_slot (h : Marked β k f g m t r)
    (cur : Scale.Scaled β k f g m) (i : Index n) (b : Nat) (hb : b ≤ 1) :
    t (slot i b) = if (cut n r).1 = i ∧ delta β k f g m i (cut n r).2 = b
      then 1 else m (slot i b) := by
  rw [h _ (by unfold slot recordAddr; omega)]
  have pos := delta_nonneg cur (cut_valid n r)
  refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
  apply propext
  constructor
  · intro hit
    unfold slot recordAddr at hit
    have same : (cut n r).1 = i := Fin.ext (by omega)
    rw [← same]
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,d⟩
    rw [d,Int.toNat_natCast]
    exact ⟨by omega,rfl⟩

theorem Marked.flags (h : Marked β k f g m t r)
    (cur : Scale.Scaled β k f g m) (lt : r < 3^n) (before : FlagsOk β k f g m (r+1)) :
    FlagsOk β k f g t r := by
  intro i b hb
  have eq := h.same _ (.inr (.inl ⟨i,rfl⟩))
  have update : Seen β k f g t r i b ↔
      ((cut n r).1 = i ∧ delta β k f g m i (cut n r).2 = b) ∨
        Seen β k f g m (r+1) i b := by
    unfold Seen delta
    rw [eq]
    constructor
    · rintro ⟨q,le,hi,hit⟩
      by_cases e : q = r
      · subst q; exact .inl hit
      · exact .inr ⟨q,by omega,hi,hit⟩
    · rintro (hit|⟨q,le,hi,hit⟩)
      · exact ⟨r,Nat.le_refl _,lt,hit⟩
      · exact ⟨q,by omega,hi,hit⟩
  rw [h.at_slot cur i b hb,update]
  split
  · rename_i hit
    exact ⟨by unfold IsDigit; decide,fun _ => .inl hit,fun _ => by decide⟩
  · rename_i miss
    rw [or_iff_right miss]
    exact before i b hb

theorem Safe.range {j : Nat} (h : Safe n j) : j < 10 ∨ 64 ≤ j := by
  have room := Pack.base_room n
  rcases h with h|⟨i,rfl⟩|h
  · exact .inl h
  · unfold recordAddr; omega
  · omega

theorem FlagsOk.frame (h : FlagsOk β k f g m r) (same : ∀ j, 64 ≤ j → t j = m j) :
    FlagsOk β k f g t r := by
  intro i b hb
  unfold Seen delta
  rw [same (slot i b) (by unfold slot recordAddr; omega),
    same (recordAddr n i.val) (by unfold recordAddr; omega)]
  exact h i b hb

end MSSC.RAM.Flow.Walk
