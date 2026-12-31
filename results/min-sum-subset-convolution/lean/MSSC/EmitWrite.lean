import MSSC.EmitVisit
import MSSC.EmitMath

/-! A concrete visitor stores the reported payloads consecutively.
Register 34 points just past the written prefix. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W a b c N : Nat} {m t : Mem} {ds expected : List Report} {x y : Int}

def PairsTape (m : Mem) (a : Nat) : List Report → Prop
  | [] => True
  | (x,y)::ds => m a = x ∧ m (a+1) = y ∧ PairsTape m (a+2) ds

theorem PairsTape.congr (tape : PairsTape m a ds)
    (same : ∀ j, a ≤ j → j < a+2*ds.length → t j = m j) : PairsTape t a ds := by
  induction ds generalizing a with
  | nil => trivial
  | cons e ds ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨first,second,tail⟩ := tape
    rw [List.length_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans first,
      (same _ (by omega) (by omega)).trans second,
      ih tail (fun j hj hj' => same j (by omega) (by omega))⟩

theorem PairsTape.push (tape : PairsTape m a ds)
    (left : m (a+2*ds.length) = x) (right : m (a+2*ds.length+1) = y) :
    PairsTape m a (ds ++ [(x,y)]) := by
  induction ds generalizing a with
  | nil => exact ⟨left,right,trivial⟩
  | cons e ds ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨first,second,tail⟩ := tape
    rw [List.length_cons,show a+2*(ds.length+1) = a+2+2*ds.length by omega] at left right
    exact ⟨first,second,ih tail left right⟩

def writePair : Cmd :=
  .seq (.op (.store 34 15))
  (.seq (.op (.add 34 34 3))
  (.seq (.op (.store 34 14))
        (.op (.add 34 34 3))))

theorem writePair_eval (ptr : m 34 = c) (one : m 3 = 1) (first : m 15 = x)
    (second : m 14 = y) (lo : 80 ≤ c) (last : Addr H W (c+2)) (dx : Data W x) (dy : Data W y) :
    ∃ t, Eval H W writePair m t 4 ∧ t 34 = ↑(c+2 : Nat) ∧ t c = x ∧ t (c+1) = y ∧
      (∀ j, j ≠ 34 → j ≠ c → j ≠ c+1 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 34) : Addr H W j := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₃₄ := reg 34 (by decide)
  have next : Addr H W (c+1) := last.down (by omega)
  let u := write m c x
  let v := write u 34 (c+1 : Nat)
  let s := write v (c+1) y
  have e₁ := Eval.store r₃₄ (reg 15 (by decide)) (last.down (by omega)) dx ptr first
  have e₂ := Eval.binary .add (m:=u) r₃₄ r₃₄ r₃ next.data
    (by simp [Bin.apply,u,write,show 34 ≠ c by omega,show 3 ≠ c by omega,ptr,one])
  have e₃ := Eval.store (m:=v) r₃₄ (reg 14 (by decide)) next dy (write_same ..)
    (by simp [v,u,write,show 14 ≠ c by omega,second])
  have e₄ := Eval.binary .add (m:=s) r₃₄ r₃₄ r₃ last.data
    (by simp [Bin.apply,s,v,u,write,show 34 ≠ c+1 by omega,show 3 ≠ c+1 by omega,
      show 3 ≠ c by omega,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),write_same ..,?_,?_,?_⟩
  · simp [s,v,u,write,show c ≠ 34 by omega]
  · simp [s,write,show c+1 ≠ 34 by omega]
  · intro j h₁ h₂ h₃
    simp [s,v,u,write,h₁,h₂,h₃]

def writeWork (a : Nat) (expected : List Report) (j : Nat) :=
  j = 34 ∨ a ≤ j ∧ j < a+2*expected.length

def Written (a : Nat) (expected : List Report) (m : Mem) (ds : List Report) :=
  m 34 = ↑(a+2*ds.length : Nat) ∧ PairsTape m a ds ∧ ds <+: expected

theorem written_start (ptr : m 34 = a) : Written a expected m [] :=
  ⟨ptr,trivial,List.nil_prefix⟩

theorem write_visitor (lo : 80 ≤ a) (stack : 80 ≤ b) (last : Addr H W (a+2*expected.length))
    (sep : a+2*expected.length ≤ b ∨ b+N ≤ a)
    (fit : ∀ e ∈ expected, Data W e.1 ∧ Data W e.2) :
    Visitor writePair H W 4 b N (writeWork a expected) (Written a expected) expected := by
  constructor
  · intro j hj
    unfold writeWork at hj
    unfold Away
    omega
  · intro m t ds state same
    obtain ⟨ptr,src,pre⟩ := state
    have size := pre.length_le
    refine ⟨(same 34 (by decide) (by unfold Away; omega)).trans ptr,src.congr ?_,pre⟩
    intro j hj hj'
    exact same j (by omega) (by unfold Away; omega)
  · intro m ds x y state _ one first second pre
    obtain ⟨ptr,src,_⟩ := state
    have size := pre.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at size
    have mem : (x,y) ∈ expected := pre.subset (List.mem_append_right ds List.mem_cons_self)
    obtain ⟨dx,dy⟩ := fit _ mem
    obtain ⟨t,run,next,left,right,save⟩ :=
      writePair_eval ptr one first second (by omega) (last.down (by omega)) dx dy
    refine ⟨t,4,Nat.le_refl _,run,⟨?_,?_,pre⟩,?_⟩
    · rw [next,List.length_append,List.length_cons,List.length_nil]
      omega
    · apply PairsTape.push _ left right
      exact src.congr (fun j hj hj' => save _ (by omega) (by omega) (by omega))
    · intro j no
      unfold writeWork at no
      exact save j (by omega) (by omega) (by omega)

end MSSC.RAM.Flow.OrderK
