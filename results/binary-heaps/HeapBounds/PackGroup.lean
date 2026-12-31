import HeapBounds.PackRows

/-! Repeat a comparison tree and cut its outputs in batches of equal size.
Only the marginal law of a single copy enters the average. -/

namespace HeapBounds.Repack
open HeapBounds.Tree

variable {N n h p : ℕ} {s : Tree}

theorem collect {g : Prog} (fs : Fits n s) (len : s.keys.length = n) (gp : Good n s g)
    (m : ℕ) (mn : m*n ≤ N) :
    ∃ z : Ranks N → ℕ, avg z = m * mean n g ∧
      Can z (fun σ ts => Like N s ts ∧ ts.length = m ∧
        labels ts = ↑(List.range (m*n)) ∧ Ordered σ ts) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,by simp [avg],?_⟩
    apply Can.pure []
    simp [Like,labels,Ordered]
  | succ m ih =>
    rw [Nat.succ_mul] at mn
    obtain ⟨z,ez,hz⟩ := ih (by omega)
    obtain ⟨q,em,hq⟩ := interval_copy fs len gp mn
    refine ⟨fun σ => z σ + q.cost (value σ),?_,?_⟩
    · rw [avg_add,em,ez,Nat.cast_succ,add_mul,one_mul]
    apply hz.seq
    intro ts _ f
    refine ⟨q.bind (fun t => f (t::ts)),fun σ => ?_⟩
    let t := q.run (value σ)
    obtain ⟨ct,et,ht,used⟩ := hq σ
    refine ⟨t::ts,?_,Prog.run_bind _ _ _,(Prog.cost_bind _ _ _).le,
      Prog.uses_bind q (fun t => f (t::ts)) _ _ used⟩
    rintro ⟨sim,le,e,ho⟩
    refine ⟨?_,by simp [le],?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · refine ⟨ct,fun i hi => ?_⟩
        have mem : i ∈ lab (q.run (value σ)) := Multiset.mem_coe.mpr hi
        rw [et] at mem
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show i ∈ segment (m*n) n from Multiset.mem_coe.mp mem)
        have := List.mem_range.mp hj
        omega
      · exact sim u hu
    · rw [labels_list_cons,e,add_comm,Nat.succ_mul,← segment_append,show lab t = _ from et]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ht
      · exact ho u hu

def reserve (p h : ℕ) := h * restFee p h + 4 * count p
def perGroup (p h : ℕ) := h * sortFee p + reserve p h

theorem bulk (hs : Complete h s) (q : ℕ) (ts : List Tree) (sim : Like N s ts)
    (len : ts.length = q * count p) :
    Can (fun _ : Ranks N => q * (h * sortFee p)) (fun σ a => Ordered σ ts →
      Packed σ (q * count p * (s.keys.length+1)) (q * count p)
        (q * reserve p h) (labels ts) a) := by
  induction q generalizing ts with
  | zero =>
    simp only [zero_mul,List.length_eq_zero_iff] at len
    subst ts
    apply Can.pure (0,0)
    intro σ _
    constructor <;> simp [width,labels,allowance,Ready]
  | succ q ih =>
    let l := ts.take (count p)
    let r := ts.drop (count p)
    rw [Nat.succ_mul] at len
    have e : l ++ r = ts := List.take_append_drop _ _
    have sl : Like N s l := fun t ht => sim t (e ▸ List.mem_append_left _ ht)
    have sr : Like N s r := fun t ht => sim t (e ▸ List.mem_append_right _ ht)
    have a := groupRows (p:=p) hs le_rfl l sl (by simp [l,len])
    have b := ih r sr (by simp [r,len])
    rw [show (fun _ : Ranks N => (q+1)*(h*sortFee p)) =
      fun _ => q*(h*sortFee p)+h*sortFee p by funext; ring]
    apply b.seq
    intro u _
    apply a.map (fun _ => le_rfl)
    intro v _
    refine ⟨(u.1+v.1,u.2+v.2),?_⟩
    intro σ hv hu o
    have z := (hu (fun i hi => o i (e ▸ List.mem_append_right _ hi))).add
      (hv (fun i hi => o i (e ▸ List.mem_append_left _ hi)))
    have lsum : labels r + labels l = labels ts := by
      rw [add_comm,← labels_add,Multiset.coe_add,e]
    rw [lsum] at z
    rw [Nat.succ_mul,Nat.succ_mul,add_mul]
    exact z

/-- Each group produces a stock whose labels are disjoint from the
remaining filler labels. The random variable z counts only the invocations
of the original comparison program. -/
theorem prepare {g : Prog} (hs : Complete h s) (fs : Fits n s) (len : s.keys.length = n)
    (gp : Good n s g) (q p : ℕ) (mn : q*count p*n ≤ N) :
    ∃ z : Ranks N → ℕ, avg z = q * (count p : ℝ) * mean n g ∧
      Can (fun σ => z σ + q*(h * sortFee p)) (fun σ a =>
        Packed σ (q * count p * (n+1)) (q * count p)
          (q * reserve p h) (↑(List.range (q*count p*n))) a) := by
  obtain ⟨z,ez,hz⟩ := collect fs len gp _ mn
  refine ⟨z,by rw [ez,Nat.cast_mul],?_⟩
  apply hz.seq
  intro ts ex
  obtain ⟨σ,sim,l,_,_⟩ := ex
  apply (bulk hs q ts sim l).weaken (fun _ => le_rfl)
  rintro σ a ha ⟨_,_,e,ord⟩
  simpa only [len,e] using ha ord

end HeapBounds.Repack
