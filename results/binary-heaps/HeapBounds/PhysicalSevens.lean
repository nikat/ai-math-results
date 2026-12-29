import HeapBounds.PhysicalResume

/-! The first round builds every seven before looking up the sorted source addresses. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Encoding Upper Upper.Realization
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Fifteen Inventory.Lower.Fifteen.Allocation
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 12000
set_option Elab.async false

variable {k : ℕ} {s t : Inventory.Sample k}



open Inventory.Lower (compress localCost units)
def atSeven (e : Fin 7 ↪ Fin (2^k-1)) : SevenInput :=
  ⟨e 0,e 1,e 2,e 3,e 4,e 5,e 6⟩

theorem atSeven_keys (e : Fin 7 ↪ Fin (2^k-1)) :
    (atSeven e).keys ⊆ List.range (2^k-1) := by
  intro x hx
  simp only [atSeven,SevenInput.keys,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact List.mem_range.mpr (Fin.isLt _)

theorem pair_sevens (s : Sample k) {i : ℕ} (hi : i < 2^k/16) :
    (fromRow s hi).a = atSeven (Lower.block k (source s (2*i)) (source_spec s _ (by omega)).1) ∧
    (fromRow s hi).b = atSeven (Lower.block k (source s (2*i+1)) (source_spec s _ (by omega)).1) := by
  have a : 2*i < 2^k/8 := by omega
  have b : 2*i+1 < 2^k/8 := by omega
  have d : source s (2*i) ≠ source s (2*i+1) :=
    fun e => by have := source_injective s a b e; omega
  have u := (source_spec s _ a).1
  have v := (source_spec s _ b).1
  have left (x) : pairSite s hi (left7 x) = Lower.block k _ u x := sites_left hi u v d x
  have right (x) : pairSite s hi (right7 x) = Lower.block k _ v x := sites_right hi u v d x
  simp only [fromRow,sevenAt,left,right,atSeven,and_self]

theorem atSeven_view (hk : 5 ≤ k) (s : Sample k) (c : Fin (2^k)) (h : c.val < 2^k/8) :
    (atSeven (Lower.block k c h)).view (value s) = seven s c := by
  obtain ⟨j,hj,rfl⟩ := onto s c h
  obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 hk
  have hi : j/2 < 2^k/16 := by omega
  obtain ⟨_,e,g⟩ := row_values s hi
  rw [(pair_sevens s hi).1] at e
  rw [(pair_sevens s hi).2] at g
  rcases show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega with t|t
  · generalize j / 2 = m at hi e g t
    subst j
    exact e
  · generalize j / 2 = m at hi e g t
    subst j
    exact g

def initial (k : ℕ) (c : Fin (2^k)) :=
  if h : c.val < 2^k/8 then (atSeven (Lower.block k c h)).make stop else .pure .nil
def recorded7 (s : Sample k) (c : Fin (2^k)) := trace (initial k c) (value s)
def fee7 (s : Sample k) (c : Fin (2^k)) :=
  if h : c.val < 2^k/8 then localCost (compress (Lower.block k c h) s) else 0

theorem seven_len (a : SevenInput) (v : Val) :
    (trace (a.make stop) v).length = (a.view v).comparisons := by
  obtain ⟨z,e,_,c⟩ := evaluate7 v a stop
  rw [trace_length,c,← e]
  rfl

theorem study7 (hk : 5 ≤ k) :
    Study (fun _ : Sample k => ()) recorded7 (fun s => ∑ i, fee7 s i) := by
  apply Study.batch
  intro i
  let p (s : Sample k) := initial k i
  have ok (s : Sample k) : Inside (List.range (2^k-1)) (trace (p s) (value s)) := by
    unfold p initial
    split
    · rename_i h
      obtain ⟨z,r,u,b,g⟩ := (atSeven (Lower.block k i h)).build (value s)
      rw [u.log,stop,trace,List.append_nil]
      exact b.uses.sub (fun _ h => atSeven_keys _ (g.mem_iff.mp h))
    · simp [trace,Inside]
  have eq : (fun s => fee7 s i) = fun s : Sample k => (trace (p s) (value s)).length := by
    funext s
    unfold fee7 p initial
    split
    · rename_i h
      rw [seven_len,atSeven_view hk,seven,dite_eq_left h]
      rfl
    · rfl
  rw [eq]
  exact Study.trace_of p (fun _ _ _ => rfl) ok

theorem same7 (hk : 5 ≤ k) (e : recorded7 s = recorded7 t) : Alike s t := by
  constructor
  intro c
  by_cases h : c.val < 2^k/8
  · have p := congrFun e c
    simp only [recorded7,initial,dite_eq_left h] at p
    let a := atSeven (Lower.block k c h)
    obtain ⟨x,l,f,_⟩ := a.build (value s)
    obtain ⟨y,r,g,_⟩ := a.build (value t)
    have d := (consume (k:=stop) (j:=stop) f g p).1
    rw [← atSeven_view hk s c h,← atSeven_view hk t c h,← MarkedBuild.seven_kind f,
      ← MarkedBuild.seven_kind g,d]
  · simp [seven,h]

theorem fee7_eq (s : Sample k) : units k (∑ i, fee7 s i) = sevenCost k s := by
  unfold units sevenCost
  rw [Nat.cast_sum,mul_sum]
  refine congrArg (· / (2:ℝ)^k) (sum_congr rfl ?_)
  intro i _
  by_cases h : i.val < 2^k/8 <;> simp [fee7,h]

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.study7
