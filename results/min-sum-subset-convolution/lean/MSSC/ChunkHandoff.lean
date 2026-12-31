import MSSC.ChunkCorrection

/-! The split handoff retains the address of the expanded mask
table. It will also serve as the base of the bounded workspace. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}
variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))
variable {I z y : Nat} {ls : List (Join.Label n)}

theorem handoff (hn : 1 ≤ n) (whole : p.plan.Whole p.field) (pos : 0 < V)
    (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (rd : StageK.Seed p β k f g h q i V 0 j J I H W R v x a b z ls)
    (anc : Anchor (fixed R) v m) (one : m 3 = 1) (mod : m 46 = V) (ptr : m 49 = x) :
    ∃ t, Eval H W (StageK.command j J) m t (StageK.cost p i) ∧
      PayK.Ready p.plan p.field p.opened p.maps β k q f g h i V I H W b b x 0 t ls ∧
      (∀ j, held R j → t j = m j) := by
  let s := p.stage i
  have base := ShapeK.base_eq (s:=s) (d:=x)
  have bound : 135*2^n ≤ b := Nat.le_trans rd.found.low
    (Nat.le_trans (Nat.le_add_right ..) rd.found.mid)
  have sep := rd.found.sep
  have lo := rd.low
  have mid := rd.mid
  have pow := Nat.two_pow_pos (p.maps i).bits
  have last : Addr H W x := rd.found.far.down (by rw [KeyK.within_eq]; omega)
  obtain ⟨t,ev,count,head,table,dst,inp,info,save⟩ := StageK.load_eval p whole pos width rd anc one ptr
  have protect (l : Nat) (hl : fixed R l) : t l = m l := by
    have st := rd.allowed l hl
    have stable := st.1.1.2
    rw [KeyK.within_eq] at stable
    exact save l st.1.1.1.1 (rd.found.protect l hl).2 (by omega) (by omega) st.1.2.1
  have same (l : Nat) (hl : needs p i j x a l) :=
    (protect l (rd.found.need l hl)).trans (anc l (rd.found.need l hl))
  obtain ⟨num,first,second⟩ := ShiftK.dataWords_spec s rd.found.source
  have shared : ShiftK.Shared s β k q V f g h t x := by
    refine ⟨(save 49 (by decide) (by decide) (by omega) (by omega) (by omega)).trans ptr,
      (same _ (by unfold needs; omega)).trans num,first.change ?_,second.change ?_,
      prepared_transfer hn rd.found.axes (fun l hl => same l (.inl hl)),
      (save 46 (by decide) (by decide) (by omega) (by omega) (by omega)).trans mod⟩
    · intro y hy top
      rw [ShapeK.span_tp] at top
      unfold ShapeK.srcA at hy top
      exact same y (by unfold needs; change _ ∨ _ ∨ _ ∨ _ ∨ x+3 ≤ y ∧ y < ShapeK.base s x; omega)
    · intro y hy top
      rw [ShapeK.span_jp] at top
      unfold ShapeK.srcC ShapeK.srcA at hy top
      exact same y (by unfold needs; change _ ∨ _ ∨ _ ∨ _ ∨ x+3 ≤ y ∧ y < ShapeK.base s x; omega)
  have cap := (protect _ rd.limit).trans ((anc _ rd.limit).trans rd.cap)
  refine ⟨t,ev,
    ⟨rd.keys,shared,count,head,table,dst,cap,inp,info,bound,Nat.le_refl _,rd.room,
      rd.found.far⟩,?_⟩
  intro l hl
  rcases hl with (hl|hl)|hl
  · exact protect l hl
  all_goals
    exact save l (by unfold QuotaK.retained; omega) (by omega) (by omega)
      (by omega) (by omega)

end MSSC.RAM.Flow.ChunkK
