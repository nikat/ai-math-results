import MSSC.EmitVisit
import MSSC.KronWidth

/-! Stream a join into an array of counters. The positive payload is
a one-based row number and the nonpositive payload is the negative
column number. Only the counters and three temporary registers are
written, regardless of the number of matches. -/
namespace MSSC.RAM.Flow.OrderK
open List

variable {H W a b M N P w : Nat} {m t initial : Mem}
  {x y : Int} {ds es expected : List Report}

def bumpOffset (P : Nat) (e : Report) : Nat :=
  (e.1-1).toNat * P + (-e.2).toNat

def bumpCount (P : Nat) (ds : List Report) (j : Nat) :=
  ds.countP (fun e => decide (bumpOffset P e = j))

theorem bumpCount_perm (h : ds.Perm es) (P j : Nat) : bumpCount P ds j = bumpCount P es j :=
  h.countP_eq _

theorem bumpCount_push (ds : List Report) (e : Report) (P j : Nat) :
    bumpCount P (ds ++ [e]) j = bumpCount P ds j + if bumpOffset P e = j then 1 else 0 := by
  simp [bumpCount,List.countP_append,List.countP_cons]

def bump : Cmd :=
  .seq (.op (.sub 37 15 3))
  (.seq (.op (.mul 37 37 36))
  (.seq (.op (.sub 37 37 14))
  (.seq (.op (.add 37 37 35))
  (.seq (.op (.load 38 37))
  (.seq (.op (.add 39 38 3))
        (.op (.store 37 39)))))))

theorem bump_eval (base : m 35 = a) (stride : m 36 = P) (one : m 3 = 1)
    (row : m 15 = x) (col : m 14 = y) (pos : 0 < P) (xpos : 0 < x) (yneg : y ≤ 0)
    (inside : bumpOffset P (x,y) < M) (lo : 80 ≤ a) (last : Addr H W (a+M))
    (old : Data W (m (a+bumpOffset P (x,y))))
    (inc : Data W (m (a+bumpOffset P (x,y))+1)) :
    ∃ t, Eval H W bump m t 7 ∧
      t (a+bumpOffset P (x,y)) = m (a+bumpOffset P (x,y))+1 ∧
      (∀ j, j < 37 ∨ 39 < j → j ≠ a+bumpOffset P (x,y) → t j = m j) := by
  let r := (x-1).toNat
  let i := bumpOffset P (x,y)
  let dst := a+i
  have rowEq : (r : Int) = x-1 := by unfold r; omega
  have colEq : ((-y).toNat : Int) = -y := by omega
  have ii : i = r*P+(-y).toNat := rfl
  have ri : r ≤ r*P := Nat.le_mul_of_pos_right _ pos
  have small : i < M := inside
  have reg (j : Nat) (hj : j ≤ 39) : Addr H W j := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₃₇ := reg 37 (by decide)
  have r₃₈ := reg 38 (by decide)
  have r₃₉ := reg 39 (by decide)
  have address : Addr H W dst := last.down (by unfold dst; omega)
  let u := write m 37 r
  let v := write u 37 (r*P : Nat)
  let s := write v 37 i
  let d := write s 37 dst
  let c := write d 38 (m dst)
  let f := write c 39 (m dst+1)
  have e₁ := Eval.binary .sub (m:=m) r₃₇ (reg 15 (by decide)) r₃
    (last.down (j:=r) (by omega)).data (by rw [Bin.apply,row,one,rowEq])
  have e₂ := Eval.binary .mul (m:=u) r₃₇ r₃₇ (reg 36 (by decide))
    (last.down (j:=r*P) (by omega)).data (by simp [Bin.apply,u,write,stride])
  have e₃ := Eval.binary .sub (m:=v) r₃₇ r₃₇ (reg 14 (by decide))
    (last.down (j:=i) (by omega)).data
    (by simp [Bin.apply,v,u,write,col,ii,colEq,Int.sub_eq_add_neg])
  have e₄ := Eval.binary .add (m:=s) r₃₇ r₃₇ (reg 35 (by decide)) address.data
    (by simp [Bin.apply,s,v,u,write,base,dst,Int.add_comm])
  have e₅ := Eval.load (m:=d) r₃₈ r₃₇ address old (write_same ..) (by
    change d dst = m dst
    simp [d,s,v,u,write,show dst ≠ 37 by unfold dst; omega])
  have e₆ := Eval.binary .add (m:=c) r₃₉ r₃₈ r₃ inc
    (by change c 38 + c 3 = m dst + 1; simp [c,d,s,v,u,write,one])
  have e₇ := Eval.store (m:=f) r₃₇ r₃₉ address inc (by simp [f,c,d,write]) (write_same ..)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),write_same ..,?_⟩
  intro j hj away
  have ne : j ≠ dst := away
  simp [f,c,d,s,v,u,write,ne,show j ≠ 37 by omega,show j ≠ 38 by omega,show j ≠ 39 by omega]

def bumpWork (a M j : Nat) := (37 ≤ j ∧ j ≤ 39) ∨ a ≤ j ∧ j < a+M

def Bumped (initial : Mem) (a M P : Nat) (expected : List Report)
    (m : Mem) (ds : List Report) :=
  m 35 = a ∧ m 36 = P ∧ ds <+: expected ∧
    ∀ j, j < M → m (a+j) = initial (a+j) + (bumpCount P ds j : Int)

theorem bumped_start (base : m 35 = a) (stride : m 36 = P) : Bumped m a M P expected m [] :=
  ⟨base,stride,List.nil_prefix,by simp [bumpCount]⟩

theorem Bumped.finish (state : Bumped initial a M P expected t expected)
    (perm : expected.Perm es) (j : Nat) (hj : j < M) :
    t (a+j) = initial (a+j) + (bumpCount P es j : Int) := by
  rw [state.2.2.2 j hj,bumpCount_perm perm]

private theorem counter_data {s : Int} {i : Nat}
    (bound : s.natAbs+i ≤ 2^w) (bits : w+2 ≤ W) : Data W (s+i) := by
  have cap : (s+i).natAbs ≤ 2^w := Nat.le_trans (Int.natAbs_add_le ..) (by simpa using bound)
  exact Nat.le_trans (Kron.width_of_pow cap) bits

theorem bump_visitor (pos : 0 < P) (lo : 80 ≤ a) (stack : 80 ≤ b)
    (last : Addr H W (a+M)) (sep : a+M ≤ b ∨ b+N ≤ a)
    (fit : ∀ e ∈ expected, 0 < e.1 ∧ e.2 ≤ 0 ∧ bumpOffset P e < M)
    (room : ∀ j, j < M → (initial (a+j)).natAbs + expected.length ≤ 2^w)
    (bits : w+2 ≤ W) :
    Visitor bump H W 7 b N (bumpWork a M) (Bumped initial a M P expected) expected := by
  constructor
  · intro j hj
    unfold bumpWork at hj
    unfold Away
    omega
  · intro m t ds state same
    obtain ⟨base,stride,pre,values⟩ := state
    refine ⟨(same 35 (by decide) (by unfold Away; omega)).trans base,
      (same 36 (by decide) (by unfold Away; omega)).trans stride,pre,?_⟩
    intro j hj
    exact (same _ (by omega) (by unfold Away; omega)).trans (values _ hj)
  · intro m ds x y state _ one row col pre
    obtain ⟨base,stride,_,values⟩ := state
    have mem : (x,y) ∈ expected := pre.subset (List.mem_append_right ds List.mem_cons_self)
    obtain ⟨xpos,yneg,inside⟩ := fit _ mem
    let i := bumpOffset P (x,y)
    have valid : i < M := inside
    have cap := room i valid
    have size := pre.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at size
    have count : bumpCount P ds i ≤ ds.length := List.countP_le_length
    have old : Data W (m (a+i)) := by
      rw [values i valid]
      exact counter_data (by omega) bits
    have inc : Data W (m (a+i)+1) := by
      rw [values i valid,Int.add_assoc,←Int.natCast_succ]
      exact counter_data (by omega) bits
    obtain ⟨t,run,next,save⟩ :=
      bump_eval base stride one row col pos xpos yneg inside lo last old inc
    refine ⟨t,7,Nat.le_refl _,run,⟨(save 35 (by decide) (by omega)).trans base,
      (save 36 (by decide) (by omega)).trans stride,pre,?_⟩,?_⟩
    · intro j hj
      rw [bumpCount_push]
      by_cases eq : bumpOffset P (x,y) = j
      · subst j
        rw [next,values _ inside]
        simp [Int.add_assoc]
      · rw [save _ (by omega) (by omega),values _ hj,ite_eq_right eq,Nat.add_zero]
    · intro j no
      unfold bumpWork at no
      exact save _ (by omega) (by omega)

end MSSC.RAM.Flow.OrderK
