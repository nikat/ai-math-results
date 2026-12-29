import HeapBounds.RankView

/-!
# The second free key after the upper T insertion

The guarded order is x, then t, then the shuffle of the remaining
thirteen and the partner. If y lies below t, project it into the six
keys under the former seven. The resulting view has uniform multiplicity
even conditioned on all decisions before insertion.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open scoped Classical
noncomputable section

variable {p : Prog} {h : Log} (D : Frame p h)

theorem fresh_y : Absent D.y 30 D.held.full := by
  apply pool_family (singleton_family D.x) D.held.absent _ _
  · intro w hw
    have e : w = [D.x] := by simpa [singletonKey] using hw
    simp [e,Shuffle.Pure,key,D.fresh.1.symm]
  · exact pool_family D.held.held D.held.partner D.absentT D.absentU

def projected_law (A : Orders) (sub : A ⊆ D.held.full) : View (lifted D A) (addKey D.y A) := by
  let P := fun w : Word => right (key D.y) w ∈ A
  have eq : (addKey D.y D.held.full).filter P = addKey D.y A := by
    have red : D.held.full.filter (· ∈ A) = A := by
      ext w
      rw [mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    unfold P
    rw [addKey_project (fresh_y D) (fun w => w ∈ A),red]
  exact ((View.ambient D).take P (lifted D A) (fun _ => mem_filter)).transport eq

namespace View
variable {s : Sample} {A B : Orders} {m n x y : ℕ}

theorem below_top (A : Orders) (y : ℕ) : Top (below y A) y :=
  fun _ h => (mem_filter.mp h).2

theorem remove_below (A : Orders) (y : ℕ) : residual (below y A) y = residual A y := by
  ext w
  simp [mem_residual,below]

theorem remove_above (a : Absent x m A) (y : ℕ) :
    residual (above x y (addKey x A)) x = below y A := by
  rw [above,remove_below,branch,addKey_project a (fun w => w.head? = some y)]
  have absent : Absent x m (below y A) := fun _ h => a _ (mem_filter.mp h).1
  have eq : residual (singletonKey x) x = {[]} := by
    ext w
    simp [mem_residual,singletonKey]
  change residual (pool (singletonKey x) (below y A)) x = _
  rw [residual_left (singleton_family x) absent x (by simp [key]),eq]
  ext w
  simp [pool,weaves]

end View

def afterX := above D.x D.t D.held.full
def afterT := below D.t D.held.old

theorem afterX_sub : afterX D ⊆ D.held.full := (filter_subset _ _).trans (filter_subset _ _)

theorem afterT_eq : residual (afterX D) D.x = afterT D :=
  View.remove_above D.held.absent D.t

theorem postT : residual (afterT D) D.t = pool (pool D.A D.B) D.U := by
  rw [afterT,View.remove_below,Held.old]
  have l := head_of_pure_top D.held.held D.held.topT D.held.existsT
  change residual (pool D.held.T D.held.U) D.held.t = _
  rw [residual_left D.held.held D.held.partner D.held.t l,D.held.rest]
  rfl

theorem topX : Top (afterX D) D.x := View.below_top _ _
theorem topT : Top (afterT D) D.t := View.below_top _ _

theorem freshX : Absent D.y 30 (afterX D) := fun _ h => fresh_y D _ (afterX_sub D h)

theorem freshT : Absent D.y 29 (afterT D) :=
  fun w h => (family_residual (freshX D) D.x) w (by rw [afterT_eq]; exact h)

def guard_view : View (guardT D) (addKey D.y (afterX D)) := by
  have eq : guardT D = lifted D (afterX D) := by
    ext σ
    rw [guardT,mem_filter,onT_mem,lifted,mem_filter,and_assoc]
    exact and_congr_right fun ht => by rw [afterX,loss_iff D ht,not_lt]
  rw [eq]
  exact projected_law D _ (afterX_sub D)

def guard_lower := low (guardT D) D.y D.x
def guard_tail := low (guard_lower D) D.y D.t

def lower_view : View (guard_lower D) (addKey D.y (afterT D)) := by
  rw [← afterT_eq]
  exact (guard_view D).precedes (freshX D) (topX D)

def tail_view : View (guard_tail D) (addKey D.y (pool (pool D.A D.B) D.U)) := by
  rw [← postT]
  exact (lower_view D).precedes (freshT D) (topT D)

theorem guard_tail_eq : guard_tail D = low (guardT D) D.y D.t := by
  ext σ
  simp only [guard_tail,guard_lower,low,mem_filter,guardT]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by have h := a.1.2; have f := a.2; omega⟩,a.2⟩⟩

theorem guard_upper : 31 * (high (guardT D) D.y D.t).card = 2 * (guardT D).card := by
  have a := (guard_view D).chance (freshX D) (topX D)
  have b := (lower_view D).chance (freshT D) (topT D)
  have split (s : Sample) (x y) : (high s x y).card + (low s x y).card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ y)
  have u := split (guardT D) D.y D.t
  have v := split (guardT D) D.y D.x
  have w := split (guard_lower D) D.y D.t
  rw [← guard_tail_eq] at u
  unfold guard_tail at u
  unfold guard_lower at *
  omega

theorem freshA : Absent D.y 6 D.A := orders_avoid _
  (fun hy => D.fresh.2.1 (List.mem_cons_of_mem _ (List.mem_append_left _ hy))) D.length6

theorem freshB : Absent D.y 7 D.B := orders_avoid _
  (fun hy => D.fresh.2.1 (List.mem_cons_of_mem _ (List.mem_append_right _ hy))) D.length7

def focusA : View (guard_tail D) (addKey D.y D.A) := by
  have a : Family D.s true 13 (pool D.A D.B) := by
    rw [← D.held_residual]
    exact family_residual D.held.held D.t
  have b : Family D.s false 15 D.U := D.held.partner
  have ab : Absent D.y 13 (pool D.A D.B) :=
    pool_family D.held.first D.held.second (freshA D) (freshB D)
  let view := (tail_view D).focus a b ab D.absentU
  exact view.focus D.held.first D.held.second (freshA D) (freshB D)

end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.guard_upper
#print axioms HeapBounds.HeldVisit.Posterior.focusA
