import MSSC.StageLoad
import MSSC.StageRoom
import MSSC.StageBounds

/-! Discharge the local program obligation for one joint trial. The
result does not depend on the initial contents of the report area. -/
namespace MSSC.RAM.Flow.StageK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}


theorem assemble (hn : 1 ≤ n) (whole : p.plan.Whole p.field) (pos : 0 < V)
    (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (rd : Seed p β k f g h q i V B j J I H W R v x a b z ls) :
    Assemble p β k f g h q i V B I H W R v x (cost p i) (command j J) := by
  let s := p.stage i
  have base := ShapeK.base_eq (s:=s) (d:=x)
  have bound : 135*2^n ≤ b := Nat.le_trans rd.found.low
    (Nat.le_trans (Nat.le_add_right ..) rd.found.mid)
  have sep := rd.found.sep
  have lo := rd.low
  have mid := rd.mid
  have pow := Nat.two_pow_pos (p.maps i).bits
  have last : Addr H W x := rd.found.far.down (by rw [KeyK.within_eq]; omega)
  refine ⟨last,?_⟩
  intro m anc _ one mod ptr
  obtain ⟨t,ev,count,head,table,dst,inp,info,save⟩ := load_eval p whole pos width rd anc one ptr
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
  refine ⟨t,_,b,b,ls,Nat.le_refl _,ev,
    ⟨rd.keys,shared,count,head,table,dst,cap,inp,info,bound,Nat.le_refl _,rd.room,
      rd.found.far⟩,by omega,rd.allowed,?_⟩
  intro l hl
  rcases hl with (hl|hl)|hl
  · exact protect l hl
  all_goals
    exact save l (by unfold QuotaK.retained; omega) (by omega) (by omega)
      (by omega) (by omega)

end MSSC.RAM.Flow.StageK
