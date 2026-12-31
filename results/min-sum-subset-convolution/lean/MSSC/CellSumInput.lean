import MSSC.CellSumSettle

/-! A single weighted sum and two unsorted tapes suffice. Their
enumeration orders are unrelated. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


variable {a q p : Nat} {ls : List (Join.Label n)} {zs : List OrderK.Report}

theorem extend_keys (perm : ls.Perm ((s.cellKeys F).filter opened)) :
    ∃ keys : List (Join.Label n), keys.Perm (s.cellKeys F) ∧ keys.filter opened = ls := by
  let closed := (s.cellKeys F).filter (fun l => !opened l)
  refine ⟨ls ++ closed, (perm.append_right _).trans (List.filter_append_perm _ _),?_⟩
  have yes : ls.filter opened = ls := List.filter_eq_self.mpr fun l hl =>
    (List.mem_filter.mp (perm.mem_iff.mp hl)).2
  have no : closed.filter opened = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    have := (List.mem_filter.mp hl).2
    simp only [Bool.not_eq_true'] at this
    simp [this]
  rw [List.filter_append,yes,no,List.append_nil]

structure Input (β k : Nat) (f g h : Table n) (i : Nat) (pos : 0 < V)
    (H W a q p : Nat) (m : Mem) (ls : List (Join.Label n)) (zs : List OrderK.Report) : Prop where
  keys : ls.Perm ((s.cellKeys F).filter opened)
  reports : zs.Perm (stageTags s F maps i pos p β k f g h)
  dim : m 0 = n
  zero : m 2 = 0
  one : m 3 = 1
  two : m 10 = 2
  field : m 4 = (mask F).val
  src : m 21 = q
  rem : m 25 = zs.length
  radix : m 28 = ↑(2^n : Nat)
  dst : m 29 = ↑(a+3*ls.length : Nat)
  base : m 33 = a
  size : m 30 = ls.length
  digits : m 31 = ↑(2*n+(maps i).bits : Nat)
  axis : Data W (m 32)
  modulus : Data W (m 46)
  dense : m 35 = ↑(gross s F opened maps β k f g h i V)
  kernel : m 36 = ↑(2^(maps i).bits : Nat)
  left : OrderK.Raw m a (ls.map fun l => (cellIndex l,0,(weight s F maps i l : Int)))
  tape : OrderK.PairsTape m q zs
  lo : 80 ≤ a
  sep : a+3*(ls.length+zs.length) ≤ q
  last : Addr H W (q+2*zs.length)
  far : Addr H W (a+12*(ls.length+zs.length)+2*zs.length)

def cost (β k : Nat) (f g h : Table n) (i V : Nat) :=
  settleTime n (2*n+(maps i).bits) ((s.cellKeys F).filter opened).length
    (ShiftK.answer (s.stagePlan F maps i) β k V f g h)

theorem corrected (whole : s.Whole F) (pos : 0 < V) (width : 2*n+2*(maps i).bits+7 ≤ W)
    (rd : Input s F opened maps β k f g h i pos H W a q p m ls zs) :
    ∃ t l, l ≤ cost s F opened maps β k f g h i V ∧ Eval H W settle m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(count V (original s F opened maps β k f g h)) ∧
      (∀ j, QuotaK.retained j → j < a ∨ a+12*(ls.length+zs.length)+2*zs.length ≤ j → t j = m j) := by
  obtain ⟨keys,perm,eq⟩ := extend_keys s F opened rd.keys
  have cover : ∀ z ∈ zs, tagLabel F z ∈ keys := by
    intro z hz
    obtain ⟨l,hl,ok⟩ := stageTags_mem s F maps i pos p β k f g h (rd.reports.mem_iff.mp hz)
    rw [tagLabel_eq F ok]
    exact perm.mem_iff.mpr hl
  have valid := stageTags_valid s F maps i pos p β k f g h
  unfold cost
  rw [←rd.keys.length_eq,←stageTags_length s F maps i pos p β k f g h,←rd.reports.length_eq]
  refine settle_eval F opened (weight s F maps i) keys zs
    (fun l _ => (weight_range s F maps i l).1) (perm.nodup_iff.mpr (s.cellKeys_nodup F))
    cover (fun l _ => Nat.le_trans (weight_range s F maps i l).2
      (Nat.pow_le_pow_right (by decide) (by omega))) (by omega) (by omega)
    (congrArg List.length eq) rd.dim rd.zero rd.one rd.two rd.field rd.src rd.rem rd.radix rd.dst
    rd.base rd.size rd.digits rd.axis rd.modulus rd.dense rd.kernel (Nat.two_pow_pos _)
    (by rw [eq]; exact rd.left) rd.tape (fun z hz => valid z (rd.reports.mem_iff.mp hz)) rd.lo
    rd.sep rd.last rd.far ?_ (ShiftK.fit (by omega) (gross_le s F opened maps β k f g h i whole pos))
  rw [(rd.reports.map _).sum_nat]
  exact gross_eq s F opened maps β k f g h i pos p whole

end MSSC.RAM.Flow.CellSumK
