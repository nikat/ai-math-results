import MSSC.ShapeRead
import MSSC.ShapeFinish
import MSSC.ShapeCheck

/-! Finish a slice with a reduced quota. One flag records a negative
remainder, the other records failed equality tests. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

variable {p : Part n} {ps : List (Part n)} {test : Part n → Nat}
  {over bad side : Bool}

def body (side : Bool) := Cmd.seq read (.seq (checkRule side) finish)

def overflow (C : Index n) (p : Part n) := decide (p.quota < p.positions.countP (bitsOf C))

def mismatch (side : Bool) (C D : Index n) (test : Part n → Nat) (p : Part n) :=
  violation side (p.positions.countP (bitsOf C)) (p.positions.countP (bitsOf D)) p.quota (test p)

def stored (F : Index n) (p : Part n) := (p.positions.filter (bitsOf F)).length

theorem body_eval (side : Bool) (h : Cursor m a b (N+1) F C D over bad)
    (src : Source m a test (p::ps)) (fit : Fits test p) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a+3+p.positions.length ≤ b) (large : n+1 ≤ b)
    (far : Addr H W (b+3+p.positions.length)) (ctr : Addr H W N) :
    ∃ t l, l ≤ 23*p.positions.length+51 ∧ Eval H W (body side) m t l ∧
      Cursor t (a+3+p.positions.length) (b+3+stored F p) N F C D
        (over || overflow C p) (bad || mismatch side C D test p) ∧
      t b = stored F p ∧ t (b+1) = ↑(p.quota-p.positions.countP (bitsOf C) : Nat) ∧
      QuotaK.Tape t (b+3) (weights (p.positions.filter (bitsOf F))) ∧
      Preserve b (3+stored F p) m t := by
  have hi : 80 ≤ b := by omega
  obtain ⟨s,ev,state,q,num,out,fr⟩ := read_eval h src fit bits lo sep large far
  have low (j : Nat) (hj : skips j) (small : j < 80) := fr j hj (by omega)
  obtain ⟨size,qfit,zfit⟩ := fit
  have bound (A : Index n) : p.positions.countP (bitsOf A) ≤ n+1 :=
    Nat.le_trans List.countP_le_length (by omega)
  obtain ⟨u,l,time,run,flag,save⟩ := checkRule_eval side state.zero state.one state.count
    state.check q num ((low _ (by decide) (by decide)).trans h.flag) (bound C) (bound D)
    qfit zfit bits (far.down (by omega))
  have pass (j : Nat) (hj : j < 11 ∨ 16 < j ∧ j ≠ 22) := save j (by omega) (by omega)
  have back (j : Nat) (hj : j = 24 ∨ j = 25 ∨ j = 7) :=
    (pass _ (by omega : j < 11 ∨ 16 < j ∧ j ≠ 22)).trans
      (low j (by unfold skips; omega) (by omega))
  have cap := List.length_filter_le (bitsOf F) p.positions
  obtain ⟨t,r,cost,go,len,need,dst,left,error,keep⟩ := finish_eval
    ((pass _ (by decide)).trans state.zero) ((pass _ (by decide)).trans state.one)
    ((pass _ (by decide)).trans state.dst) ((pass _ (by decide)).trans state.count)
    ((pass _ (by decide)).trans q) ((back _ (by decide)).trans h.left)
    ((back _ (by decide)).trans h.dst) ((back _ (by decide)).trans h.error)
    hi (far.down (by omega)) ctr (bound C) qfit bits
  have stable : Preserve b (3+stored F p) m t := by
    intro i hj away
    unfold stored at away
    unfold common at hj
    exact (keep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((pass i (by omega)).trans (fr i (by unfold skips; omega) (by omega)))
  have reg (j : Nat) (hj : j < 7 ∨ j = 10) :=
    stable j (by unfold common; omega) (by omega)
  have carry (j : Nat) (hj : j = 21 ∨ j = 22) :=
    keep j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨_,_,?_,ev.seq (run.seq go),
    ⟨(reg _ (by decide)).trans h.zero,(reg _ (by decide)).trans h.one,
      (reg _ (by decide)).trans h.two,(reg _ (by decide)).trans h.free,
      (reg _ (by decide)).trans h.base,(reg _ (by decide)).trans h.extra,
      error,(carry _ (by decide)).trans flag,left,
      (carry _ (by decide)).trans ((pass _ (by decide)).trans state.src),dst⟩,
    len,need,QuotaK.tape_congr out ?_,stable⟩
  · unfold ShapeK.cost; omega
  · intro i hj _
    exact (keep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (pass i (by omega))

end MSSC.RAM.Flow.ShapeK
