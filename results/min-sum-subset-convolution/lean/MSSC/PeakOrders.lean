import MSSC.PeakCap
import MSSC.PeakMargins

/-!
An alternative to rounding conditional frequencies. For each chunk histogram
array optimize the three columns independently. The bound uses exact type
counts, including classes of size one and empty regions.
-/
namespace MSSC.Covering

def peakOrders (t : Triple) (n : Nat) : List (List Nat) :=
  (candidates t (sqrtChunks n)).flatMap fun qs => chunkOrders (peakMargins t qs)

def peakFamily (t : Triple) (n : Nat) (hn : n = (tripleShape t).flatten.length) :
    Family (tripleShape t) where
  orders := peakOrders t n
  valid := by
    intro p hp
    obtain ⟨qs,hqs,hp⟩ := List.mem_flatMap.mp hp
    have prof := (mem_candidates.mp hqs).2
    have fit := (peakMargins_spec hqs).1
    have ok := chunkOrders_perm _ p hp
    rw [(fit.perm.trans prof).length_eq] at ok
    exact ok
  covers := by
    intro w hw
    obtain ⟨qs,hqs,k⟩ := arrays_complete (sqrtChunks n) w
      ((sqrtChunks_sum n).trans (hn.trans hw.length_eq.symm))
    have mem : qs ∈ candidates t (sqrtChunks n) :=
      mem_candidates.mpr ⟨hqs,k.flatten_perm.symm.trans hw⟩
    obtain ⟨fit,ha,hb,hc,_⟩ := peakMargins_spec mem
    obtain ⟨p,hp,u,us,hu,au,v,vs,hv,av,z,zs,hz,az,e⟩ :=
      chunkOrders_cover _ w (fit.arranged k)
    exact ⟨p,List.mem_flatMap.mpr ⟨qs,mem,hp⟩,
      u,us,hu,au.trans ha,v,vs,hv,av.trans hb,z,zs,hz,az.trans hc,e⟩

theorem peak_local {t : Triple} {n : Nat} {qs : Shape}
    (hn : n = (tripleShape t).flatten.length) (h : qs ∈ candidates t (sqrtChunks n)) :
    (chunkOrders (peakMargins t qs)).length * pieces t ≤
      ((2^chunkLoss n)^3 * (4*n+2)^(n.sqrt+1)) * whole t := by
  let ts := peakMargins t qs
  obtain ⟨fit,a,b,c,hp⟩ := peakMargins_spec h
  obtain ⟨mem,perm⟩ := mem_candidates.mp h
  have len : (ts.map (fun t => (tripleShape t).flatten)).flatten.length ≤ n :=
    Nat.le_of_eq ((fit.perm.trans perm).length_eq.trans hn.symm)
  have size : ts.length ≤ n.sqrt+1 := by
    rw [show ts.length = _ from fit.length_eq,←List.length_map (f:=List.length),
      arrays_sizes mem]
    exact sqrtChunks_length n
  have h₁ := chunk_dual_ratio ts len
  have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < 4*n+2) size)
    (merged_dual a b c)
  apply ratio_back
  apply Nat.le_trans (Nat.mul_le_mul_left _ hp)
  rw [Nat.mul_left_comm, Nat.mul_assoc ((2^chunkLoss n)^3)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans h₁ h₂)

theorem sum_ratio {α : Type} {f : α → List (List Nat)} {s : List α} {d cap : Nat}
    (h : ∀ x ∈ s, (f x).length * d ≤ cap) :
    (s.flatMap f).length * d ≤ s.length * cap := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,Nat.add_mul,List.length_cons,
      Nat.succ_mul,Nat.add_comm _ cap]
    exact Nat.add_le_add (h _ List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

def globalLoss (n : Nat) := 11*(n.sqrt+1)*(n.log2+1)

theorem globalLoss_sublinear : Schedule.Sublinear globalLoss :=
  Schedule.sqrtLogLoss 11

theorem overhead_le (n : Nat) :
    2^chunkLoss n * ((2^chunkLoss n)^3 * (4*n+2)^(n.sqrt+1)) ≤ 2^globalLoss n := by
  have a : 4*n+2 ≤ 2^(3*(n.log2+1)) := by
    have b : n+1 ≤ 2^(n.log2+1) := Nat.lt_log2_self
    have e : 4 ≤ 2^(2*(n.log2+1)) :=
      Nat.pow_le_pow_right (n:=2) (by decide) (i:=2) (by omega)
    rw [show 3*(n.log2+1) = 2*(n.log2+1)+(n.log2+1) by omega,Nat.pow_add]
    exact Nat.le_trans (by omega : 4*n+2 ≤ 4*(n+1)) (Nat.mul_le_mul e b)
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left a (n.sqrt+1)))) ?_
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold chunkLoss globalLoss
  rw [Nat.mul_right_comm 3 (n.log2+1),Nat.mul_assoc 2,Nat.mul_assoc 3,Nat.mul_assoc 11]
  omega

/-- The global cover costs the exact multinomial ratio times a subexponential
factor. This is a count of selected orders, including all repetitions. -/
theorem peakOrders_bound {t : Triple} {n : Nat}
    (h : n = (tripleShape t).flatten.length) :
    (peakOrders t n).length * pieces t ≤ 2^globalLoss n * whole t := by
  unfold peakOrders
  apply Nat.le_trans (sum_ratio (fun _ hq => peak_local h hq))
  rw [←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (Nat.mul_le_mul_right _ (candidates_bound t n)) (overhead_le n)

end MSSC.Covering
