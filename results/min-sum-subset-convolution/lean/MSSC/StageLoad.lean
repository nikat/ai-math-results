import MSSC.StageBasis
import MSSC.StageDeliver

/-! A single fixed program expands a generator tape and moves the
open keys into the report area. It only uses the true stage numbers. -/
namespace MSSC.RAM.Flow.StageK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}


def command (j J : Nat) := Cmd.seq (init j) (deliver J)

theorem load_eval (whole : p.plan.Whole p.field) (pos : 0 < V)
    (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (rd : Seed p β k f g h q i V B j J I H W R v x a b z ls)
    (anc : Anchor (fixed R) v m) (one : m 3 = 1) (ptr : m 49 = x) :
    let M := 2^(p.maps i).bits
    let r := PayK.payLabels n b M ls.length
    let dest := PayK.reservedTags n b M ls.length B
    ∃ t, Eval H W (command j J) m t
        (ShiftK.tableCost n (p.maps i).bits+17+(9+(7*(2*p.keys.length)+60))) ∧
      t (x-3) = ↑M ∧ t (x-2) = b ∧ QuotaK.Tape t b (CellSumK.maskTable (p.stage i).D) ∧
      t 55 = dest ∧ OrderK.PairsTape t r (CellSumK.labelPairs ls) ∧
      PayK.Header t dest b M (PayK.payWeights b M ls.length) ls.length
        (2*n+(p.maps i).bits) r (p.gross β k f g h i V) (mask p.field).val ∧
      (∀ l, QuotaK.retained l → l ≠ 55 → l ≠ x-3 → l ≠ x-2 →
        l < b ∨ x-offset (I-1)-3 ≤ l → t l = m l) := by
  have same (l : Nat) (hl : needs p i j x a l) := anc l (rd.found.need l hl)
  have dim : m 0 = n := (same 0 (.inl (.inl (by decide)))).trans rd.found.axes.scaled.arrays.size
  have src := get_params rd.found.params (m:=m)
    (fun l hl hr => same l (.inr (.inr (.inl ⟨hl,hr⟩))))
  have read := QuotaK.tape_congr rd.found.gens (t:=m) (by
    intro l hl hr
    rw [ShiftK.basis_length] at hr
    exact same l (.inr (.inl ⟨hl,hr⟩)))
  have dc := ShiftK.fit (W:=W) (p:=(p.maps i).bits+2*n) (by omega) (moving_cap_le p.plan p.field p.opened p.maps β k f g h i)
  have last : Addr H W x := rd.found.far.down (by rw [KeyK.within_eq]; omega)
  obtain ⟨u,ev,zero,unit,table,cnt,base,keep⟩ :=
    init_eval (p.stage i).D ptr dim one src read (by omega) dc rd.found.low rd.found.mid
      rd.found.sep last
  clear dim
  have p₀ := Nat.two_pow_pos n
  have p₁ := Nat.two_pow_pos (p.maps i).bits
  have room := rd.room
  unfold PayK.reservedLimit PayK.payLimit at room
  have gap := rd.gap
  have lo := rd.low
  have mid := rd.mid
  have left : b+2^(p.maps i).bits ≤ x-offset (I-1)-3 := by omega
  have sep : x-offset (I-1)-3 ≤ x-offset J-3 := by unfold offset; omega
  have head : x-offset J ≤ x-7 := by unfold offset; omega
  have gap₀ : 80 ≤ x-offset J-3 := Nat.le_trans (by omega : 80 ≤ b+2^(p.maps i).bits) (Nat.le_trans left sep)
  have lim : b+2^(p.maps i).bits ≤ x-7 := Nat.le_trans (Nat.le_trans left sep) (Nat.le_trans (Nat.sub_le ..) head)
  change ∀ l, _ → _ → _ → _ → l < b ∨ b+2^(p.maps i).bits ≤ l → _ at keep
  have plan := get_params rd.plan (m:=u) (by
    intro l hl hr
    exact (keep l (by unfold QuotaK.retained; omega) (by omega) (by omega) (by omega)
      (by omega)).trans (anc l (rd.setup l hl hr)))
  have raw := QuotaK.tape_congr rd.raw (t:=u) (by
    intro l hl hr
    rw [packet_length] at hr
    exact (keep l (by unfold QuotaK.retained; omega) (by omega) (by omega) (by omega)
      (by omega)).trans (anc l (rd.data l hl hr)))
  obtain ⟨t,run,dst,inp,info,save⟩ :=
    deliver_eval p whole pos width gap plan raw zero unit
      ((keep 49 (by decide) (by decide) (by omega) (by omega) (by omega)).trans ptr)
      lo mid last rd.room
  rw [rd.keys.length_eq] at run
  refine ⟨_,ev.seq run,(save _ (by unfold QuotaK.retained; omega) (by omega) (by omega)).trans cnt,
    (save _ (by unfold QuotaK.retained; omega) (by omega) (by omega)).trans base,
    QuotaK.tape_congr table ?_,dst,inp,info,?_⟩
  · intro l hl hr
    rw [CellSumK.maskTable_length] at hr
    exact save l (by unfold QuotaK.retained; omega) (by omega) (.inl hr)
  · intro l hl ne h₁ h₂ h₃
    exact (save l hl ne (by omega)).trans (keep l hl ne h₁ h₂ (by omega))

end MSSC.RAM.Flow.StageK
