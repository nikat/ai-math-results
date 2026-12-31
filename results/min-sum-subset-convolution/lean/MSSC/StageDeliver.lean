import MSSC.StageSeed
import MSSC.StageCopy

/-! Install the open labels and the scalar header. The gap between
them is reserved for the report requests. -/
namespace MSSC.RAM.Flow.StageK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}

variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))

variable {I z y : Nat} {ls : List (Join.Label n)}

def deliver (J : Nat) := Cmd.seq (readMap J) copyBoth

theorem deliver_eval (whole : p.plan.Whole p.field) (pos : 0 < V)
    (width : 2*n+2*(p.maps i).bits+7 ≤ W) (gap : J < I)
    (src : params m x J z (2*ls.length) (PayK.payLabels n b (2^(p.maps i).bits) ls.length)
      (PayK.reservedTags n b (2^(p.maps i).bits) ls.length B))
    (raw : QuotaK.Tape m z (packet p β k f g h i V b ls))
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 49 = x)
    (low : 80 ≤ z) (mid : z+2*ls.length+8 ≤ b) (far : Addr H W x)
    (room : PayK.reservedLimit n b (2^(p.maps i).bits) ls.length B ≤ x-offset (I-1)-3) :
    let M := 2^(p.maps i).bits
    let r := PayK.payLabels n b M ls.length
    let dest := PayK.reservedTags n b M ls.length B
    ∃ t, Eval H W (deliver J) m t (9+(7*(2*ls.length)+60)) ∧
      t 55 = dest ∧ OrderK.PairsTape t r (CellSumK.labelPairs ls) ∧
      PayK.Header t dest b M (PayK.payWeights b M ls.length) ls.length
        (2*n+(p.maps i).bits) r (p.gross β k f g h i V) (mask p.field).val ∧
      (∀ l, QuotaK.retained l → l ≠ 55 → l < b+M ∨ x-offset (I-1)-3 ≤ l → t l = m l) := by
  let M := 2^(p.maps i).bits
  let r := PayK.payLabels n b M ls.length
  let dest := PayK.reservedTags n b M ls.length B
  have layout := PayK.reserveLayout (Nat.le_refl B)
    (far.down (Nat.le_trans room (by omega))) room
  have large : b+M ≤ r := Nat.le_trans layout.sep
    (Nat.le_trans (Nat.le_add_right ..) layout.past)
  have pm : 0 < M := Nat.two_pow_pos _
  have endAt : dest+2*B ≤ x-offset (I-1)-3 := layout.stop
  have left : r+2*ls.length ≤ dest-8 := layout.beforeLabels
  have last := far.down (j:=dest) (by omega)
  have space : 80+offset J+3 ≤ x := by unfold offset at endAt ⊢; omega
  obtain ⟨v,load,start,num,labelsAt,tagsAt,keep⟩ := readMap_eval base one src space far
    (far.down (by omega)).data (far.down (by omega)).data (far.down (j:=r) (by omega)).data last.data
  have data := QuotaK.tape_congr raw (t:=v) (by
    intro l hl _
    exact keep l (by omega) (by omega) (by omega) (by omega) (by omega))
  rw [←labels_length ls] at num
  have fit := packet_fit p whole pos width layout (β:=β) (k:=k) (f:=f) (g:=g) (h:=h)
  obtain ⟨t,run,tape,info,save⟩ := copyBoth_eval
    ((keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero)
    ((keep 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans one)
    start num labelsAt tagsAt data (header_length ..) fit low
    (by rw [labels_length]; exact Nat.le_trans mid (Nat.le_trans (Nat.le_add_right ..) large))
    (by rw [labels_length]; exact left) last
  rw [labels_length] at run save
  have stays (l : Nat) (hl : QuotaK.retained l)
      (off : l < b+M ∨ x-offset (I-1)-3 ≤ l) : t l = v l := by
    unfold QuotaK.retained at hl
    exact save l (by unfold copySafe; omega) (by change l < r ∨ r+2*ls.length ≤ l; omega)
      (by change l < dest-8 ∨ dest ≤ l; omega)
  refine ⟨_,load.seq run,(stays 55 (by decide) (by omega)).trans tagsAt,
    labels_pairs tape,header_tape layout.header info,?_⟩
  intro l hl ne off
  refine (stays l hl off).trans ?_
  unfold QuotaK.retained at hl
  exact keep l (by omega) (by omega) (by omega) (by omega) ne

end MSSC.RAM.Flow.StageK
