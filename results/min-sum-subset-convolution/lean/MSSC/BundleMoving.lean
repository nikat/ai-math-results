import MSSC.BundleScan
import MSSC.BundleAxis
import MSSC.BundleSums

/-! Instantiate one job by the moving counter. Each entry has its
own quota source and can reuse the same mask buffer. -/
namespace MSSC.RAM.Flow.BundleK
open Covering Covering.Bundle ExactFilter ScoreK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

def movingJob (β k : Nat) (f g h : Table n) (q i V x : Nat) : Job :=
  ⟨x,p.hits β k f g h i V,(p.pool β k f g h i).cap,
    12+ShiftK.cost (p.stage i) (AxisK.digits n β q)⟩

def needs (i j x a z : Nat) :=
  axisKept n z ∨ a ≤ z ∧ z < a+(p.maps i).bits ∨ x-offset j-3 ≤ z ∧ z ≤ x-offset j ∨
    z = x+1 ∨ x+3 ≤ z ∧ z < ShapeK.base (p.stage i) x

structure Located (β k : Nat) (f g h : Table n) (q i j H W : Nat)
    (R : Nat → Prop) (v : Mem) (x a b : Nat) : Prop where
  axes : AxisK.Prepared β k q f g h p.plan.r v
  source : QuotaK.Tape v (x+1) (ShiftK.dataWords (p.stage i))
  gens : QuotaK.Tape v a (ShiftK.basis (p.stage i).D)
  params : ScoreK.params v x j a (p.maps i).bits b (p.pool β k f g h i).cap
  low : 135*2^n ≤ a
  mid : a+(p.maps i).bits ≤ b
  sep : b+2^(p.maps i).bits ≤ x-offset j-3
  far : Addr H W (KeyK.within (p.stage i) x)
  need : ∀ z, needs p i j x a z → fixed R z
  protect : ∀ z, fixed R z → ShiftK.saved (p.stage i) b x z ∧ z ≠ 55

theorem located_runs (posN : 1 ≤ n) (rd : Located p β k f g h q i j H W R v x a b)
    (hk : k ≤ β) (pos : 0 < V) (fits : V ≤ 2^q) (bits : AxisK.digits n β q+4 ≤ W)
    (width : (p.maps i).bits+2*n+2 ≤ W) :
    Runs (ScoreK.fetch j) V H W R v (movingJob p β k f g h q i V x) := by
  let s := p.stage i
  have base := ShapeK.base_eq (s:=s) (d:=x)
  have lo := rd.low
  have mid := rd.mid
  have sep := rd.sep
  have pow := Nat.two_pow_pos n
  have B := Nat.two_pow_pos (p.maps i).bits
  refine ⟨rd.far.down (by change x ≤ KeyK.within s x; rw [KeyK.within_eq]; omega),?_⟩
  intro m anc z one mod ptr
  have same (j' : Nat) (hj : needs p i j x a j') := anc j' (rd.need j' hj)
  obtain ⟨num,first,second⟩ := ShiftK.dataWords_spec s rd.source
  have sh : ShiftK.Shared s β k q V f g h m x := by
    refine ⟨ptr,(same _ (by unfold needs; omega)).trans num,first.change ?_,second.change ?_,
      prepared_transfer posN rd.axes (fun z hz => same z (.inl hz)),mod⟩
    · intro y hy top
      rw [ShapeK.span_tp] at top
      unfold ShapeK.srcA at hy top
      exact same y (by unfold needs; change _ ∨ _ ∨ _ ∨ _ ∨ x+3 ≤ y ∧ y < ShapeK.base s x; omega)
    · intro y hy top
      rw [ShapeK.span_jp] at top
      unfold ShapeK.srcC ShapeK.srcA at hy top
      exact same y (by unfold needs; change _ ∨ _ ∨ _ ∨ _ ∨ x+3 ≤ y ∧ y < ShapeK.base s x; omega)
  have header : params m x j a s.D.bits b (p.pool β k f g h i).cap := by
    obtain ⟨a₀,a₁,a₂,a₃⟩ := rd.params
    exact ⟨(same _ (by unfold needs; omega)).trans a₀,(same _ (by unfold needs; omega)).trans a₁,
      (same _ (by unfold needs; omega)).trans a₂,(same _ (by unfold needs; omega)).trans a₃⟩
  have tape : QuotaK.Tape m a (ShiftK.basis s.D) := by
    apply QuotaK.tape_congr rd.gens
    intro y hy top
    rw [ShiftK.basis_length] at top
    exact same y (.inr (.inl ⟨hy,top⟩))
  have dc := ShiftK.fit width (ScoreK.moving_cap_le p.plan p.field p.opened p.maps β k f g h i)
  obtain ⟨t,l,time,ev,zero,unit,ans,cap,save⟩ := fetch_eval s sh z one header (by omega)
    tape dc hk pos fits bits width lo mid (by change b+2^(p.maps i).bits ≤ x-3; omega) rd.far
  refine ⟨_,_,time,ev,zero,unit,ans,cap,?_⟩
  intro y hy
  rcases hy with (hy|hy)|hy
  · exact save y (rd.protect y hy).1 (rd.protect y hy).2
  all_goals
    apply save y _ (by omega)
    exact ⟨⟨⟨by unfold QuotaK.retained; omega,by omega⟩,.inl (by omega)⟩,.inl (by omega)⟩

end MSSC.RAM.Flow.BundleK
