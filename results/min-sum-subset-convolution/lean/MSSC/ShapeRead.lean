import MSSC.ShapeSource
import MSSC.ShapeStart

/-! Convert one input slice into free weights. Leave room for the
reduced length, quota and radix immediately before the first weight. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

variable {p : Part n} {ps : List (Part n)} {test : Part n → Nat}
  {over bad side : Bool}

def read := Cmd.seq start scan

def cost (F : Index n) (p : Part n) :=
  10+(20*p.positions.length+3*(p.positions.filter (bitsOf F)).length+1)

def skips (i : Nat) := i < 11 ∨ 21 < i ∧ i ≠ 23 ∧ i ≠ 27

instance (j : Nat) : Decidable (skips j) := by unfold skips; infer_instance

theorem read_eval (h : Cursor m a b N F C D over bad) (src : Source m a test (p::ps))
    (fit : Fits test p) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a+3+p.positions.length ≤ b) (large : n+1 ≤ b)
    (far : Addr H W (b+3+p.positions.length)) :
    ∃ t, Eval H W read m t (cost F p) ∧
      StateAt t (a+3+p.positions.length) (b+3+(p.positions.filter (bitsOf F)).length) 0
        (p.positions.countP (bitsOf C)) (p.positions.countP (bitsOf D)) F C D ∧
      t 23 = p.quota ∧ t 27 = test p ∧
      QuotaK.Tape t (b+3) (weights (p.positions.filter (bitsOf F))) ∧
      (∀ j, skips j → j < b+3 ∨ b+3+(p.positions.filter (bitsOf F)).length ≤ j → t j = m j) := by
  obtain ⟨len,q,z,ws,_⟩ := src
  obtain ⟨size,qfit,zfit⟩ := fit
  obtain ⟨s,ev,left,quota,num,next,dst,x,y,save⟩ := start_eval h.zero h.one h.src h.dst
    len q z lo (by omega) (far.down (by omega)) (far.down (by omega))
    (far.down (by omega)) (far.down (by omega)) (far.down (by omega))
  have low (j : Nat) (hj : j < 11) := save j (.inl hj) (by omega) (by omega)
  have state : StateAt s (a+3) (b+3) p.positions.length 0 0 F C D :=
    ⟨(low _ (by decide)).trans h.zero,(low _ (by decide)).trans h.one,(low _ (by decide)).trans h.two,
      (low _ (by decide)).trans h.free,(low _ (by decide)).trans h.base,
      (low _ (by decide)).trans h.extra,dst,x,y,left,next⟩
  obtain ⟨t,run,done,out,frame⟩ := scan_eval state (QuotaK.tape_congr ws
    (fun j hj _ => save j (by omega) (by omega) (by omega))) bits (by omega) (by omega) far
    (far.down (by omega)) (far.down (by omega))
  rw [Nat.zero_add,Nat.zero_add] at done
  refine ⟨_,ev.seq run,done,(frame _ (by decide) (by omega)).trans quota,
    (frame _ (by decide) (by omega)).trans num,out,?_⟩
  intro j hj away
  unfold skips at hj
  exact (frame _ (by omega) away).trans (save _ (by omega) (by omega) (by omega))

end MSSC.RAM.Flow.ShapeK
