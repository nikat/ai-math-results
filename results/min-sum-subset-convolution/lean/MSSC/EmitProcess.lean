import MSSC.EmitBatch

/-! The stack is extended on a positive entry. All its members
are visited on every nonpositive entry at the same key. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W w a b c r i j N T : Nat} {m s t : Mem}
  {act : Cmd} {ds expected : List Report} {ps : List Int} {x y : Int}
  {R : Mem → List Report → Prop} {work : Nat → Prop}

def copyRun : Cmd :=
  .seq (.op (.add 16 25 2))
  (.op (.add 17 26 2))

theorem copyRun_eval
    (ptr : m 25 = ↑(b+ps.length : Nat)) (len : m 26 = ps.length) (zero : m 2 = 0)
    (regs : Addr H W 79) (last : Addr H W (b+ps.length)) :
    ∃ t, Eval H W copyRun m t 2 ∧
      t 16 = ↑(b+ps.length : Nat) ∧ t 17 = ↑ps.length ∧
      (∀ j, j < 15 ∨ 17 < j → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  let u1 := write m 16 ↑(b+ps.length : Nat)
  have e0 := Eval.binary .add (m:=m) (lo 16 (by decide)) (lo 25 (by decide)) (lo 2 (by decide))
    last.data (by simp [Bin.apply,ptr,zero])
  let u2 := write u1 17 ↑ps.length
  have e1 := Eval.binary .add (m:=u1) (lo 17 (by decide)) (lo 26 (by decide)) (lo 2 (by decide))
    (last.down (j:=ps.length) (by omega)).data (by simp [Bin.apply,u1,write,len,zero])
  refine ⟨u2, e0.seq (e1),
    ?_,?_,?_⟩
  · simp [u2,u1,write]
  · simp [u2]
  · intro j hj
    simp [u2,u1,write,
      show j ≠ 16 by omega,show j ≠ 17 by omega]

def process (act : Cmd) := Cmd.branch 14 2 push (.seq copyRun (visitRun act))

def after (ps : List Int) (y : Int) := if 0 < y then y::ps else ps

def Saved (work : Nat → Prop) (b N : Nat) (m t : Mem) :=
  ∀ j, j < 15 ∨ 17 < j ∧ j < 25 ∨ 26 < j → Away b N j → ¬work j → t j = m j

theorem process_eval (v : Visitor act H W T b N work R expected)
    (h : R m ds) (want : ds ++ batchFor ps (i,y) <+: expected)
    (zero : m 2 = 0) (one : m 3 = 1) (val : m 14 = y)
    (ptr : m 25 = ↑(b+ps.length : Nat)) (len : m 26 = ps.length)
    (src : Stack m b ps) (lo : 80 ≤ b) (last : Addr H W (b+N))
    (size : ps.length < N) (fit : ∀ p ∈ ps, Data W p) (weight : Data W y) :
    ∃ t l, l ≤ (batchFor ps (i,y)).length*(T+5)+5 ∧ Eval H W (process act) m t l ∧
      R t (ds ++ batchFor ps (i,y)) ∧ Stack t b (after ps y) ∧
      t 25 = ↑(b+(after ps y).length : Nat) ∧ t 26 = (after ps y).length ∧
      Saved work b N m t := by
  have reg := last.down (j:=14) (by omega)
  by_cases pos : 0 < y
  · obtain ⟨s,ev,tape,p,c,keep⟩ := push_eval one val ptr len src lo (last.down (by omega)) weight
    have same (j : Nat) (hj : j < 25 ∨ 26 < j) (away : Away b N j) : s j = m j := by
      unfold Away at away
      exact keep j (by omega) (by omega) (by omega)
    have z := (same 2 (by decide) (.inl (by omega))).trans zero
    have ok := v.stable h (t:=s) (fun j hj away => same j (by omega) away)
    simp only [batchFor,after,ite_eq_left pos,List.append_nil,List.length_nil,List.length_cons,
      ←Nat.add_assoc]
    exact ⟨_,_,by simp,.thenPos reg (by omega) ev (reg.down (by decide))
      (Int.le_of_eq z),ok,tape,p,c,fun j hj away _ => same j (by omega) away⟩
  · simp only [batchFor,after,ite_eq_right pos,List.length_map] at want ⊢
    obtain ⟨s,ev,p,c,keep⟩ := copyRun_eval ptr len zero (last.down (by omega)) (last.down (by omega))
    have ok := v.stable h (t:=s) (fun j hj _ => keep j (by omega))
    obtain ⟨t,l,time,run,done,save⟩ := visitRun_eval v ok want
      ((keep _ (by decide)).trans zero) ((keep _ (by decide)).trans one)
      ((keep _ (by decide)).trans val) p c (stack_congr src (fun j hj _ => keep j (by omega)))
      lo last (by omega) fit
    have same (j : Nat) (hj : j < 15 ∨ 17 < j) (nw : ¬work j) :=
      (save j hj nw).trans (keep j hj)
    exact ⟨_,_,by omega,.elseNonpos reg (by omega) (ev.seq run),done,
      stack_congr src (fun j hj top => same j (by omega) (v.stack hj (by omega))),
      (same _ (by decide) (v.low (by decide))).trans ptr,
      (same _ (by decide) (v.low (by decide))).trans len,fun j hj _ => same j (by omega)⟩

end MSSC.RAM.Flow.OrderK
