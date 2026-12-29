import ClockSpectra.Pump
import ClockSpectra.FiniteAction

/-! Eventual preservation of a constant input ray by all token products. -/
namespace ClockSpectra.Pump
open Profile Window

structure Ray where
  x : Bool
  n : Nat
  states : List W
  final : List W

def Ray.check (r : Ray) (P : Rules) : Bool :=
  (Prune.letters 3).all (fun i => decide (P i ∈ r.states)) &&
    r.states.all (fun w => decide (sweep P false w ∈ r.states ∧ sweep P true w ∈ r.states ∧
      run P w (List.replicate r.n r.x) ∈ r.final)) &&
    r.final.all (fun w => decide (parity w = false ∧ sweep P r.x w ∈ r.final))

theorem Ray.sound {P : Rules} {r : Ray} (h : r.check P = true) : Missing P flat := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have safe (u) (hu : u ∈ r.states) (p) : run P u p ∈ r.states := by
    induction p generalizing u with
    | nil => exact hu
    | cons x xs ih =>
      apply ih
      cases x
      · exact (h.1.2 _ hu).1
      · exact (h.1.2 _ hu).2.1
  have stable (u) (hu : u ∈ r.final) (n) :
      parity (run P u (List.replicate n r.x)) = false ∧
      feed P u (List.replicate n r.x) = List.replicate n r.x := by
    induction n generalizing u with
    | zero => exact ⟨(h.2 _ hu).1,rfl⟩
    | succ n ih =>
      obtain ⟨a,b⟩ := h.2 _ hu
      have e := ih _ b
      rw [List.replicate_succ,run,feed,e.1,e.2,a,Bool.xor_false]
      exact ⟨rfl,rfl⟩
  have rap (m n : Nat) (x : Bool) : List.replicate (m+n) x = List.replicate m x ++ List.replicate n x := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
  have even (w : W) (p) :
      parity (run P (w.flatMap P) (p ++ List.replicate (r.n * w.length) r.x)) = false := by
    induction w generalizing p with
    | nil => simp
    | cons i w ih =>
      let q := p ++ List.replicate r.n r.x
      have hu : run P (P i) q ∈ r.final := by
        rw [show q = p ++ List.replicate r.n r.x from rfl, NonErase.chain]
        exact (h.1.2 _ (safe _ (h.1.1 i (Prune.mem_letters _)) p)).2.2
      have hs := stable _ hu (r.n*w.length)
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm,rap,←List.append_assoc,
        NonErase.chain,List.flatMap_cons,run_append,run_append,parity_append,hs.1,hs.2]
      rw [← NonErase.chain,ih]
      rfl
  rintro ⟨_,w,_,hw⟩
  have a := even w []
  have b := hw.2 ([] ++ List.replicate (r.n*w.length) r.x)
  rw [a] at b
  have all (n : Nat) : tail flat n = true := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrFun (tail_next flat) n).trans ih
  exact Bool.false_ne_true (b.trans (all _))

end ClockSpectra.Pump
