import MSSC.PayKernelTable
import MSSC.PayMove
import MSSC.PayPrefix

/-! Produce the positive join records from masks and open labels.
The mask tape can be overwritten once the table has been built. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


variable {a r q p u M C B x : Nat} {ls : List (Join.Label n)} {zs : List OrderK.Report}


def labelPairs (ls : List (Join.Label n)) : List OrderK.Report :=
  ls.map fun l => ((l.1.val : Int),(l.2.val : Int))

def prepare := Cmd.seq PayKernelK.build (.seq toLabels (.seq payPrefix toTags))
def prepareCost (n M L : Nat) := PayKernelK.buildCost n M + 3 + (17*L+2) + 3

structure Source (β k : Nat) (f g h : Table n) (i : Nat) (pos : 0 < V)
    (H W a u r q p : Nat) (m : Mem) (ls : List (Join.Label n)) (zs : List OrderK.Report) : Prop where
  keys : ls.Perm ((s.cellKeys F).filter opened)
  reports : zs.Perm (stageTags s F maps i pos p β k f g h)
  dim : m 0 = n
  zero : m 2 = 0
  one : m 3 = 1
  two : m 10 = 2
  field : m 37 = (mask F).val
  src : m 38 = q
  rem : m 39 = zs.length
  radix : m 28 = ↑(2^n : Nat)
  base : m 33 = a
  size : m 30 = ls.length
  digits : m 31 = ↑(2*n+(maps i).bits : Nat)
  axis : Data W (m 32)
  modulus : Data W (m 46)
  dense : m 35 = ↑(gross s F opened maps β k f g h i V)
  start : m 24 = a
  length : m 25 = ↑(2^(maps i).bits : Nat)
  out : m 27 = u
  labels : m 34 = r
  masks : QuotaK.Tape m a (maskTable (s.stageMap F maps i))
  openTape : OrderK.PairsTape m r (labelPairs ls)
  tape : OrderK.PairsTape m q zs
  lo : 80 ≤ a
  sep : a+2^(maps i).bits ≤ u
  free : a+3*ls.length ≤ u
  past : u+2^n ≤ r
  next : r+2*ls.length ≤ q
  enough : a+3*(ls.length+zs.length) ≤ q
  last : Addr H W (q+2*zs.length)
  far : Addr H W (a+12*(ls.length+zs.length)+2*zs.length)

theorem prepare_eval {pos : 0 < V} (width : 2*n+2*(maps i).bits+7 ≤ W)
    (rd : Source s F opened maps β k f g h i pos H W a u r q p m ls zs) :
    ∃ t, Eval H W prepare m t (prepareCost n (2^(maps i).bits) ls.length) ∧
      Input s F opened maps β k f g h i pos H W a q p t ls zs ∧
      (∀ j, QuotaK.retained j → j < a ∨ r ≤ j → t j = m j) := by
  have pow := Nat.two_pow_pos n
  have lo := rd.lo
  have sep := rd.sep
  have free := rd.free
  have past := rd.past
  have next := rd.next
  have regs := rd.last.down (j:=79) (by omega)
  have top := rd.last.down (j:=u+2^n) (by omega)
  let D := s.stageMap F maps i
  obtain ⟨x,build,table,hold⟩ := PayKernelK.build_eval D rd.dim rd.zero rd.one rd.two
    rd.start rd.length rd.out rd.radix rd.masks (by omega) lo sep top
  have prev (j : Nat) (hj : PayKernelK.kept j) (le : j < 80) := hold j hj (by omega)
  obtain ⟨y,load,src,dst,ker,fr⟩ := toLabels_eval regs ((prev 2 (by decide) (by decide)).trans rd.zero)
    ((prev 34 (by decide) (by decide)).trans rd.labels) ((prev 33 (by decide) (by decide)).trans rd.base)
    ((prev 25 (by decide) (by decide)).trans rd.length) (rd.last.down (by omega)).data
    (rd.last.down (by omega)).data (rd.last.down (by omega)).data
  have pass (j : Nat) (hj : j < 4 ∨ j = 10 ∨ j = 27 ∨ j = 28 ∨ j = 30) : y j = m j :=
    (fr j (by omega)).trans (prev j (by unfold PayKernelK.kept; omega) (by omega))
  let pay := fun J : Index n => 2^(maps i).bits / D.kernel J
  have price (J : Index n) : y (u+J.val) = pay J :=
    (fr _ (by omega)).trans (table J)
  have fit (J : Index n) : Data W (pay J : Int) :=
    ScoreK.data_le (rd.last.down (j:=2^(maps i).bits) (by omega)).data (Nat.div_le_self ..)
  have labels : OrderK.PairsTape y r (labelPairs ls) := rd.openTape.congr
    (fun j hj _ => (fr _ (by omega)).trans (hold _ (by unfold PayKernelK.kept; omega) (by omega)))
  obtain ⟨v,run,endptr,raw,keep⟩ := payPrefix_eval pay ls
    ((pass 0 (by decide)).trans rd.dim) ((pass 2 (by decide)).trans rd.zero)
    ((pass 3 (by decide)).trans rd.one) src ((pass 27 (by decide)).trans rd.out)
    ((pass 28 (by decide)).trans rd.radix) dst ((pass 30 (by decide)).trans rd.size)
    labels price fit lo (by omega) free (rd.last.down (by omega)) top (by omega)
  have safe (j : Nat) (hj : PayKernelK.kept j) (ne : j ≠ 29 ∧ j ≠ 25 ∧ j ≠ 36)
      (out : j < a ∨ r ≤ j) : v j = m j := by
    have h₁ := hj
    unfold PayKernelK.kept at h₁
    exact (keep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((fr _ (by omega)).trans (hold _ hj (by omega)))
  have small (j : Nat) (hj : j < 4 ∨ j = 10 ∨ j = 28 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨
      j = 33 ∨ j = 35 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 46) :=
    safe j (by unfold PayKernelK.kept; omega) (by omega) (by omega)
  obtain ⟨t,move,field,ptr,cnt,stay⟩ := toTags_eval regs ((small 2 (by decide)).trans rd.zero)
    ((small 37 (by decide)).trans rd.field) ((small 38 (by decide)).trans rd.src)
    ((small 39 (by decide)).trans rd.rem) (rd.last.down (by have := (mask F).isLt; omega)).data
    (rd.last.down (by omega)).data (rd.last.down (by omega)).data
  have same (j : Nat) (hj : j < 4 ∨ j = 10 ∨ j = 28 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨
      j = 33 ∨ j = 35 ∨ j = 46) := (stay j (by omega)).trans (small j (by omega))
  have k₁ := (keep 36 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega)).trans ker
  rw [prepareCost,Nat.add_assoc _ _ 3,Nat.add_assoc]
  refine ⟨_,build.seq (load.seq (run.seq move)),?_,?_⟩
  · refine ⟨rd.keys,rd.reports,((same _ (by decide)).trans rd.dim),((same _ (by decide)).trans rd.zero),
      ((same _ (by decide)).trans rd.one),((same _ (by decide)).trans rd.two),field,ptr,cnt,
      ((same _ (by decide)).trans rd.radix),(stay _ (by decide)).trans endptr,
      ((same _ (by decide)).trans rd.base),((same _ (by decide)).trans rd.size),
      ((same _ (by decide)).trans rd.digits),?_,?_,((same _ (by decide)).trans rd.dense),
      (stay _ (by decide)).trans k₁,?_,?_,lo,rd.enough,rd.last,rd.far⟩
    · rw [same 32 (by decide)]; exact rd.axis
    · rw [same 46 (by decide)]; exact rd.modulus
    · exact OrderK.raw_congr raw (fun j hj _ => stay j (by omega))
    · exact rd.tape.congr (fun j hj _ => (stay j (by omega)).trans
        (safe j (by unfold PayKernelK.kept; omega) (by omega) (by omega)))
  · intro j hj out
    unfold QuotaK.retained at hj
    exact (stay j (by omega)).trans (safe j (by unfold PayKernelK.kept; omega) (by omega) out)

end MSSC.RAM.Flow.CellSumK
