import MSSC.SweepLoop
import MSSC.SweepEnter
import MSSC.SweepLeave

/-! Switch between the directory and the tensor workspace, and
account for all setup and teardown instructions. -/
namespace MSSC.RAM.Flow.SweepK
open CollectK

variable {δ : Type} {H W x y V r d j : Nat} {m t v : Mem} {R : Nat → Prop}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}
    {xs ys : List Request}

def command (body : Cmd) := Cmd.seq enter (.seq peek (.seq (scan body) leave))

def charge (tasks : List δ) (cost : δ → Nat) := (tasks.map cost).sum+7*tasks.length+17

theorem command_eval (ptr : m 49 = d) (base : m (d-1) = x) (rem : m (d-2) = tasks.length)
    (zero : m 2 = 0) (one : m 3 = 1) (mod : m 46 = V)
    (lo : 100 ≤ d) (mid : d < y) (sep : y ≤ x-9) (last : Addr H W x)
    (sub : ∀ j, BundleK.fixed R j → zone y j)
    (fits : Data W (tasks.length : Int))
    (jobsOk : Schedule body H W x y V d R v tasks jobs cost)
    (anc : ScoreK.Anchor (BundleK.fixed R) v m)
    (loc : Targets y (tasks.flatMap jobs)) (off : Clear R (tasks.flatMap jobs))
    (room : Enough W m (tasks.flatMap jobs)) :
    ∃ t l, l ≤ charge tasks cost ∧ Eval H W (command body) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 49 = d ∧ t 46 = V ∧
      t 55 = m 55 ∧ t 54 = m 54 ∧ ScoreK.Frame R m t ∧ Delta y m t (tasks.flatMap jobs) := by
  obtain ⟨u,ev,bu,ru,du,keep⟩ := enter_eval ptr base rem one lo (by omega) last fits
  obtain ⟨s,read,cnt,stay⟩ := peek_eval bu (by omega) last ru fits
  have same (j : Nat) (hj : zone y j ∨ j = 2 ∨ j = 3) : s j = m j := by
    unfold zone at hj
    exact (stay j (by omega) (by omega)).trans (keep j (by omega) (by omega) (by omega))
  have cur : Cursor x V d tasks.length s :=
    ⟨(same _ (by omega)).trans zero,(same _ (by omega)).trans one,
     (same 46 (by unfold zone; omega)).trans mod,
     (stay _ (by omega) (by omega)).trans bu,(stay _ (by omega) (by omega)).trans du,
     (stay _ (by omega) (by omega)).trans ru⟩
  have init : Enough W s (tasks.flatMap jobs) := by
    intro e he
    rw [same _ (by have := loc e he; unfold zone; omega)]
    exact room e he
  obtain ⟨w,l,le,go,done,out⟩ := scan_eval (by omega) sep last sub fits jobsOk cur cnt
    (fun j hj => (same _ (.inl (sub _ hj))).trans (anc _ hj)) loc off init
  obtain ⟨t,exit,rest,save⟩ := leave_eval done.base done.saved (by omega) (by omega) last
  have step : Delta y m t (tasks.flatMap jobs) := by
    intro j hj
    rw [save _ (by unfold zone at hj; omega) (by unfold zone at hj; omega),out _ hj,
      same _ (.inl hj)]
  have low (j : Nat) (hj : zone y j) (small : j < 80) :=
    step.frame hj (fun e he => by have := loc e he; omega)
  refine ⟨_,_,by unfold charge; omega,ev.seq (read.seq (go.seq exit)),
    (save _ (by decide) (by decide)).trans done.zero,
    (save _ (by decide) (by decide)).trans done.unit,rest,
    (low 46 (by unfold zone; omega) (by decide)).trans mod,
    low 55 (by unfold zone; omega) (by decide),low 54 (by unfold zone; omega) (by decide),?_,step⟩
  intro j hj
  rcases hj with hj|hj
  · by_cases eq : j = 49
    · subst j; exact rest.trans ptr.symm
    exact step.frame (sub j ⟨hj,eq⟩) (fun e he h => off _ he (h ▸ hj))
  exact low j (by unfold zone; omega) (by omega)

end MSSC.RAM.Flow.SweepK
