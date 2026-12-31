import MSSC.SweepInit

/-! A compact list of writes initializes the stage-dependent fields.
It can be applied before every trial, independently of old answers. -/
namespace MSSC.RAM.Flow.SweepK
open CollectK

variable {δ : Type} {H W x y V r d j : Nat} {m t v : Mem} {R : Nat → Prop}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}
    {xs ys : List Request}

variable {a b : Nat} {ws : List (Nat × Nat)} {U : Nat → Prop}

/-- Static fields can be reused, other fields must be supplied on tape. -/
def Supplies (R : Nat → Prop) (v : Mem) (ws : List (Nat × Nat)) (t : Mem) (j : Nat) :=
  R j ∧ v j = t j ∨ ∃ w ∈ ws, w.1 = j ∧ (w.2 : Int) = t j

structure Stored (H W d j a b : Nat) (R : Nat → Prop) (v : Mem)
    (ws : List (Nat × Nat)) : Prop where
  ptr : v 49 = d
  table : v (d-3) = b
  index : v (b+j) = a
  num : v (a-1) = ws.length
  lo : 100 ≤ d
  mid : d ≤ b
  sep : b+j < a-1
  tape : QuotaK.Tape v a (pairs ws)
  far : Addr H W (a+2*ws.length)
  safe : ∀ p ∈ ws, 80 ≤ p.1 ∧ p.1 < a ∧ Data W (p.2 : Int)
  nd : (ws.map Prod.fst).Nodup
  protect : ∀ i, i = 49 ∨ i = d-3 ∨ i = b+j ∨ a-1 ≤ i ∧ i < a+2*ws.length → R i
  away : ∀ p ∈ ws, ¬ R p.1

theorem Stored.run (rd : Stored H W d j a b R v ws) (quiet : ScoreK.Quiet R)
    (anc : ScoreK.Anchor R v m) (zero : m 2 = 0) (one : m 3 = 1)
    (give : ∀ i, U i → Supplies R v ws t i) :
    ∃ s, Eval H W (init j) m s (8*ws.length+9) ∧ s 2 = 0 ∧ s 3 = 1 ∧
      s 46 = m 46 ∧ s 55 = m 55 ∧ s 54 = m 54 ∧ ScoreK.Frame R m s ∧
      ScoreK.Anchor U t s := by
  have lo := rd.lo
  have sep := rd.sep
  have mid := rd.mid
  have same (i : Nat) (hi : i = 49 ∨ i = d-3 ∨ i = b+j ∨ a-1 ≤ i ∧ i < a+2*ws.length) :=
    anc i (rd.protect _ hi)
  have tape : QuotaK.Tape m a (pairs ws) := by
    apply QuotaK.tape_congr rd.tape
    intro i hl hr
    rw [pairs_length] at hr
    exact same _ (by omega)
  obtain ⟨s,ev,out,keep⟩ := init_eval ((same _ (by omega)).trans rd.ptr)
    ((same _ (by omega)).trans rd.table) ((same _ (by omega)).trans rd.index)
    ((same _ (by omega)).trans rd.num) zero one lo mid sep tape rd.far rd.safe rd.nd
  have small (i : Nat) (low : i < 11 ∨ 15 < i) (hi : i < 80) : s i = m i := by
    apply keep i low
    intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have := rd.safe w hw
    omega
  have fr : ScoreK.Frame R m s := by
    intro i hi
    apply keep i (ScoreK.quiet_reg quiet i hi).1
    intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have := rd.safe w hw
    exact rd.away w hw (hi.resolve_right (by omega))
  refine ⟨_,ev,(small 2 (by decide) (by decide)).trans zero,
    (small 3 (by decide) (by decide)).trans one,small 46 (by decide) (by decide),
    small 55 (by decide) (by decide),small 54 (by decide) (by decide),fr,?_⟩
  intro i hi
  rcases give i hi with ⟨h,eq⟩|⟨w,hw,rfl,eq⟩
  · exact (fr _ (.inl h)).trans ((anc _ h).trans eq)
  · exact (out _ hw).trans eq

end MSSC.RAM.Flow.SweepK
