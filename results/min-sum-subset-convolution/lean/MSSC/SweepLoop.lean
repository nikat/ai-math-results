import MSSC.SweepState

/-! A single loop body is reused for a runtime number of tensor
contractions. The charge includes both jumps and the decrement. -/
namespace MSSC.RAM.Flow.SweepK
open CollectK

variable {δ : Type} {H W x y V r d j : Nat} {m t v : Mem} {R : Nat → Prop}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}
    {xs ys : List Request}

def scan (body : Cmd) := Cmd.loop 12 2 (.seq body tick)

theorem scan_eval (lo : 89 ≤ x) (sep : y ≤ x-9) (last : Addr H W x)
    (sub : ∀ j, BundleK.fixed R j → zone y j)
    (fits : Data W (tasks.length : Int))
    (jobsOk : Schedule body H W x y V d R v tasks jobs cost)
    (cur : Cursor x V d tasks.length m) (cnt : m 12 = tasks.length)
    (anc : ScoreK.Anchor (BundleK.fixed R) v m)
    (loc : Targets y (tasks.flatMap jobs)) (off : Clear R (tasks.flatMap jobs))
    (room : Enough W m (tasks.flatMap jobs)) :
    ∃ t l, l ≤ (tasks.map cost).sum+7*tasks.length+1 ∧ Eval H W (scan body) m t l ∧
      Cursor x V d 0 t ∧ Delta y m t (tasks.flatMap jobs) := by
  have reg := last.down (j:=12) (by omega)
  induction tasks generalizing m with
  | nil =>
    exact ⟨m,1,by simp,.done reg (by simp [cnt]),cur,fun j _ => by simp [owed]⟩
  | cons a as ih =>
    rw [List.flatMap_cons] at loc off room ⊢
    rw [List.length_cons] at cnt fits cur ⊢
    obtain ⟨s,l,time,run,next,delta⟩ :=
      jobsOk a as (List.suffix_refl _) m cur anc room.first
    obtain ⟨u,ev,ctr,rem,save⟩ := tick_eval next.base (by omega) last next.count next.unit fits
    have low (j : Nat) (hj : zone y j) := save j (by unfold zone at hj; omega)
      (by unfold zone at hj; omega) (by unfold zone at hj; omega)
    have step : Delta y m u (jobs a) := fun j hj => (low j hj).trans (delta j hj)
    have ready : Cursor x V d as.length u := by
      refine ⟨?_,?_,?_,?_,?_,rem⟩
      all_goals rw [save _ (by omega) (by omega) (by omega)]
      all_goals first | exact next.zero | exact next.unit | exact next.modulus |
        exact next.base | exact next.saved
    have anchor := step.anchor sub (fun e he => off e (List.mem_append_left _ he)) anc
    have dst : Targets y (as.flatMap jobs) := fun e he => loc e (List.mem_append_right _ he)
    obtain ⟨t,k,budget,go,done,out⟩ :=
      ih (ScoreK.data_le fits (Nat.le_succ _)) jobsOk.tail ready ctr anchor dst
        (fun e he => off e (List.mem_append_right _ he)) (step.more dst room)
    refine ⟨t,_,?_,.again reg (by omega) (run.seq ev) (reg.down (by decide))
      (Int.le_of_eq ready.zero) go,done,step.append out⟩
    rw [List.map_cons,List.sum_cons]
    omega

end MSSC.RAM.Flow.SweepK
