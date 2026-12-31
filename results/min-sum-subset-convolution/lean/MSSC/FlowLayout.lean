import MSSC.FlowRelocate

/-! A fixed prologue starting at the unmodified RAM input. At exit,
the header and both tables are accessible without using any data
register in the range [2,64). -/
namespace MSSC.RAM.Flow.Pack

def prologue := Cmd.seq (bank 31) (.seq pointer (moveAll 31))

def home (n i : Nat) := if i < 64 then base n + (i-2) else i

structure Layout (n : Nat) (m t : Mem) : Prop where
  header : ∀ i, i < 2 → t i = m i
  data : ∀ i, 2 ≤ i → i < base n → t (home n i) = m i
  tail : ∀ i, base n + 62 ≤ i → t i = m i

variable {H W n β : Nat} {f g : Table n} {m t s : Mem}

theorem home_range {i : Nat} (lo : 2 ≤ i) (hi : i < base n) :
    64 ≤ home n i ∧ home n i < base n + 62 := by
  have far := base_room n
  rw [home]
  split <;> omega

theorem Layout.left (h : Layout n (initial n β f g).mem t) (x : Index n) :
    t (home n (2+x.val)) = f x := by
  have far := base_room n
  rw [h.data _ (by omega) (by have := x.isLt; omega),initial_left]

theorem Layout.right (h : Layout n (initial n β f g).mem t) (x : Index n) :
    t (home n (2+2^n+x.val)) = g x := by
  have far := base_room n
  rw [h.data _ (by omega) (by have := x.isLt; omega),initial_right]

theorem Layout.frame (h : Layout n m t) (same : ∀ i, i < 2 ∨ 64 ≤ i → s i = t i) :
    Layout n m s := by
  have far := base_room n
  exact ⟨fun i hi => (same i (Or.inl hi)).trans (h.header i hi),
    fun i lo hi => (same _ (Or.inr (home_range lo hi).1)).trans (h.data i lo hi),
    fun i hi => (same i (Or.inr (by omega))).trans (h.tail i hi)⟩

private theorem final_layout
    (keep : ∀ i, i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 25 → s i = save m 31 i)
    (h : Moving n 31 s t) : Layout n m t := by
  have far := base_room n
  have fixed (i : Nat) (hi : i < 2 ∨ 64 ≤ i) (other : i < base n ∨ base n+62 ≤ i) :
      t i = m i := by
    rw [h.kept i (by unfold Kept; omega) (by omega) other,
        keep i (by omega) (by omega) (by omega) (by omega),
        save_outside m 31 i (by unfold slot; omega)]
  refine ⟨fun i hi => fixed i (Or.inl hi) (by omega),?_,fun i hi => fixed i (by omega) (Or.inr hi)⟩
  intro i lo hi
  unfold home
  split
  · rename_i lt
    let j := (i-2)/2
    have hj : j < 31 := by unfold j; omega
    have pair_eq : s (slot j) = pair (m (slot j)) (m (slot j+1)) := by
      rw [keep _ (by unfold slot; omega) (by unfold slot; omega) (by unfold slot; omega)
        (by unfold slot; omega),(save_pair _ hj).1]
    obtain ⟨a,b⟩ := h.moved _ hj
    rw [pair_eq,left_pair] at a
    rw [pair_eq,right_pair] at b
    by_cases eq : i = slot j
    · rw [show base n+(i-2) = base n+2*j by unfold slot at eq; omega,a,←eq]
    · have e : slot j+1 = i := by unfold slot j at *; omega
      rw [show base n+(i-2) = base n+2*j+1 by unfold slot at e; omega,b,e]
  · exact fixed i (by omega) (Or.inl hi)

def prologueBound (n β : Nat) := 12*31+(4*n+5+31*(22*β+83))

theorem prologue_eval (hf : Bounded β f) (hg : Bounded β g)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    let m := (initial n β f g).mem
    ∃ t k, k ≤ prologueBound n β ∧ Eval H W prologue m t k ∧ Layout n m t := by
  let m := (initial n β f g).mem
  have far := base_room n
  have cap := base_addr n
  have last : Addr H W (base n+62) :=
    ⟨Nat.le_trans cap.high high,Nat.le_trans cap.width (by omega)⟩
  have pos := Nat.two_pow_pos n
  obtain ⟨k,le,ev⟩ := bank_eval hf hg (r:=31) (H:=H) (W:=W) (by decide) (by omega) (by omega)
  have sz : save m 31 0 = ↑n := by
    rw [save_outside _ _ _ (Or.inl (by decide))]
    rfl
  obtain ⟨s,ptr,z,_,dst,keep⟩ := pointer_eval sz (last.down (by omega))
  have packed (j : Nat) (hj : j < 31) : s (slot j) = pair (m (slot j)) (m (slot j+1)) := by
    rw [keep _ (by unfold slot; omega) (by unfold slot; omega)
      (by unfold slot; omega) (by unfold slot; omega)]
    exact (save_pair m hj).1
  obtain ⟨t,l,cap',move,finish⟩ := moveAll_eval (r:=31) (β:=β) (by decide) z dst packed
    (fun _ hi => initial_bound hf hg hi) last (by omega)
  refine ⟨t,k+(4*n+5+l),?_,ev.seq (ptr.seq move),final_layout keep finish⟩
  unfold prologueBound
  omega

theorem prologueBound_eq (n β : Nat) :
    prologueBound n β = 4*n + 682*β + 2950 := by
  unfold prologueBound
  omega

theorem prologue_run (hf : Bounded β f) (hg : Bounded β g) {p : Program}
    (code : Contains p 0 (prologue.emit 0)) :
    ∃ k, k ≤ 4*n + 682*β + 2950 ∧
      let t := run p (initial n β f g) k
      t.halted = false ∧ t.pc = prologue.size ∧
      Layout n (initial n β f g).mem t.mem ∧
      (∀ x : Index n, t.mem (home n (2+x.val)) = f x) ∧
      (∀ x : Index n, t.mem (home n (2+2^n+x.val)) = g x) ∧
      t.width ≤ n+4*β+14 ∧ t.high ≤ 256*2^n ∧
      t.elapsed ≤ (4*n + 682*β + 2950)*(n+4*β+14)^2 ∧
      space t ≤ 256*2^n*(n+4*β+14) := by
  obtain ⟨m,k,le,ev,layout⟩ := prologue_eval hf hg (Nat.le_refl _) (Nat.le_refl _)
  rw [prologueBound_eq] at le
  have hk := le
  have pos := Nat.two_pow_pos n
  have ini := initial_at n β f g (H:=256*2^n) (W:=n+4*β+14)
    (by clear code; omega) (by clear code; omega)
  obtain ⟨fin,time,mem⟩ := ev.cost code ini
  refine ⟨k,hk,fin.live,?_,?_,?_,?_,fin.width,fin.high,?_,mem⟩
  · rw [fin.pcEq,Nat.zero_add]
  · rw [fin.memEq]; exact layout
  · rw [fin.memEq]; exact layout.left
  · rw [fin.memEq]; exact layout.right
  · change _ ≤ 0+k*(n+4*β+14)^2 at time
    rw [Nat.zero_add] at time
    exact Nat.le_trans time (Nat.mul_le_mul_right _ hk)

end MSSC.RAM.Flow.Pack
