import MSSC.CellSumJoinInput

/-! Stable sorting and the equal-key join return exactly one payment
per open-cell report. Repeated reports retain their multiplicity. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join OrderK

variable {n w : Nat} (F : Fin n → Bool) (opened : Label n → Bool)
    (pay : Label n → Nat) (keys : List (Label n)) (zs : List Report)

private theorem singleton (l : Label n) (nd : keys.Nodup) :
    keys.filter (fun t => decide (t = l)) = if l ∈ keys then [l] else [] := by
  induction keys with
  | nil => simp
  | cons t ts ih =>
    rw [List.nodup_cons] at nd
    rw [List.filter_cons,ih nd.2]
    by_cases eq : t = l
    · subst t
      simp [nd.1]
    · simp [eq,Ne.symm eq]

theorem payLeft_at (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    {l : Label n} (mem : l ∈ keys) :
    positives ((keys.filter opened).map (payLeft pay)) (cellIndex l) =
      if opened l then [(pay l : Int)] else [] := by
  rw [positives,List.filter_map]
  have eq : ((keys.filter opened).filter
      ((fun e : Entry => decide (e.1 = cellIndex l ∧ 0 < e.2)) ∘ payLeft pay)) =
      (keys.filter opened).filter (fun t => decide (t = l)) := by
    apply List.filter_congr
    intro t ht
    have hx := positive t (List.mem_filter.mp ht).1
    simp [payLeft,cellIndex_eq,hx]
  rw [eq,singleton _ l (List.filter_sublist.nodup nd)]
  cases active : opened l <;> simp [List.mem_filter,active,mem,payLeft]

def payReports (w : Nat) :=
  reports (sortedRows (show 0 < 1 by decide) (payRaw F opened pay keys zs) w)

def payList :=
  (zs.filter (fun z => opened (tagLabel F z))).map (fun z => ((pay (tagLabel F z) : Int),(0 : Int)))

theorem payReports_perm (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (w : Nat) :
    (payReports F opened pay keys zs w).Perm (payList F opened pay zs) := by
  refine (reports_perm (arrange_perm _ _)).trans ?_
  rw [payRaw_convert,reports_append (payLeft_pos opened pay keys positive)
    (payRight_nonpos F zs),List.flatMap_map,payList]
  apply List.Perm.of_eq
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons,List.filter_cons,ih (fun t ht => cover t (List.mem_cons_of_mem _ ht))]
    have eq := payLeft_at opened pay keys positive nd (cover z List.mem_cons_self)
    cases active : opened (tagLabel F z) <;> simp [payRight,eq,active]

theorem payRaw_count (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) :
    residualCount 1 (payRaw F opened pay keys zs) =
      (zs.filter (fun z => opened (tagLabel F z))).length := by
  have eq := (payReports_perm F opened pay keys zs positive nd cover 0).length_eq
  rw [payReports,payList,List.length_map,reports_length,sortedRows,pairCount_perm (arrange_perm _ _),
    pairCount_convert] at eq
  exact eq

theorem payRaw_le (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) :
    residualCount 1 (payRaw F opened pay keys zs) ≤ zs.length := by
  rw [payRaw_count F opened pay keys zs positive nd cover]
  exact List.length_filter_le _ _

theorem payReports_mem (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (w : Nat) {e : Report}
    (he : e ∈ payReports F opened pay keys zs w) :
    ∃ l ∈ keys, opened l = true ∧ e = ((pay l : Int),0) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp
    ((payReports_perm F opened pay keys zs positive nd cover w).mem_iff.mp he)
  obtain ⟨mem,act⟩ := List.mem_filter.mp hz
  exact ⟨_,cover z mem,act,rfl⟩

theorem payReports_bound (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (bound : ∀ l ∈ keys, pay l ≤ 2^w) :
    ∀ e ∈ payReports F opened pay keys zs w, 0 < e.1 ∧ e.1.natAbs ≤ 2^w ∧ e.2 = 0 := by
  intro e he
  obtain ⟨l,hl,_,rfl⟩ := payReports_mem F opened pay keys zs positive nd cover w he
  exact ⟨by simpa using positive l hl,by simpa using bound l hl,rfl⟩

theorem payReports_sum (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (w : Nat) :
    ((payReports F opened pay keys zs w).map (fun e => e.1.toNat)).sum =
      (zs.map (costTag F opened pay)).sum := by
  rw [((payReports_perm F opened pay keys zs positive nd cover w).map
    (fun e => e.1.toNat)).sum_nat,payList,List.map_map]
  clear cover
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    cases active : opened (tagLabel F z) <;> simp [active,costTag] at ih ⊢ <;> exact ih

theorem payReports_length (w : Nat) :
    (payReports F opened pay keys zs w).length = residualCount 1 (payRaw F opened pay keys zs) := by
  rw [payReports,reports_length,sortedRows,pairCount_perm (arrange_perm _ _),pairCount_convert]

theorem payReports_le (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (w : Nat) :
    (payReports F opened pay keys zs w).length ≤ zs.length := by
  rw [payReports_length]
  exact payRaw_le F opened pay keys zs positive nd cover

/-- The join uses modulus one. Its storage and step budgets admit
one output pair per input tag even if all cells are open. -/
theorem payLinear_eval {m : Mem} {H W a : Nat}
    (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (bound : ∀ l ∈ keys, pay l ≤ 2^w)
    (large : 2*n ≤ w) (bits : w+4 ≤ W)
    (src : m 28 = a) (size : m 30 = (payRaw F opened pay keys zs).length)
    (digits : m 32 = w) (modulus : m 46 = 1)
    (lo : 80 ≤ a) (last : Addr H W (a+12*(payRaw F opened pay keys zs).length+2*zs.length))
    (read : Raw m a (payRaw F opened pay keys zs)) :
    let N := (payRaw F opened pay keys zs).length
    let ds := payReports F opened pay keys zs w
    ∃ t l, l ≤ workSteps w N zs.length ∧ Eval H W linear m t l ∧
      t 34 = ↑(a+12*N+2*ds.length : Nat) ∧ PairsTape t (a+12*N) ds ∧
      Raw t a (payRaw F opened pay keys zs) ∧ Limits a N ds.length m t := by
  have le := payRaw_le F opened pay keys zs positive nd cover
  have len := payReports_length F opened pay keys zs w
  have fit : ∀ e ∈ payReports F opened pay keys zs w, Data W e.1 ∧ Data W e.2 := by
    intro e he
    obtain ⟨_,cap,z⟩ := payReports_bound F opened pay keys zs positive nd cover bound e he
    exact ⟨Nat.le_trans (Kron.width_of_pow cap) (by omega),by rw [z]; exact
      (last.down (j:=0) (Nat.zero_le _)).data⟩
  obtain ⟨t,l,time,ev,ptr,tape,raw,frame⟩ :=
    linear_eval (w:=w) (k:=0) (show 0 < 1 by decide) src size digits modulus lo (last.down
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)) read
      (payRaw_small F opened pay keys zs large bound) (by decide) bits
      (payRaw_signed F opened pay keys zs positive) fit
  refine ⟨_,_,?_,ev,?_,tape,raw,?_⟩
  · exact Nat.le_trans time (Nat.add_le_add_left (Nat.mul_le_mul_left 9 le) _)
  · rw [len]; exact ptr
  · rw [len]; exact frame

end MSSC.RAM.Flow.CellSumK
