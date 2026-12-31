import MSSC.FlowStep

/-! Bookkeeping for descending key traversal. The distance between
the first two axis bases gives the number of keys. The cumulative
count lives at offset two in the descriptor area. -/
namespace MSSC.RAM.Flow.KeyK

variable {n H W d G A C : Nat} {m : Mem}

private def cursor : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 11 2)) (.op (.add 11 49 11))))

private theorem cursor_eval (base : m 49 = d) (lo : 80 ≤ d) (far : Addr H W (d+2)) :
    ∃ t, Eval H W cursor m t 4 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 11 = ↑(d+2 : Nat) ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 11 → t j = m j) := by
  have reg (i : Nat) (hi : i ≤ 49) : Addr H W i := far.down (by omega)
  have r₂ := reg 2 (by decide)
  have r₁₁ := reg 11 (by decide)
  let s := write m 2 0
  let t := write s 3 1
  let u := write t 11 2
  have e₁ : Eval H W (.op (.literal 2 0)) m s 1 :=
    .op (.literal r₂ (reg 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) s t 1 :=
    .op (.literal (reg 3 (by decide)) (reg 1 (by decide)).data)
  have e₃ : Eval H W (.op (.literal 11 2)) t u 1 := .op (.literal r₁₁ r₂.data)
  have e₄ := Eval.binary .add (m:=u) r₁₁ (reg 49 (by decide)) r₁₁ far.data
    (by simp [Bin.apply,u,t,s,write,base])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,write_same ..,?_⟩
  · simp [u,t,s,write]
  · simp [u,t,write]
  · intro j hj hk hl
    simp [u,t,s,write,hj,hk,hl]

def start : Cmd := .seq cursor (.seq (.op (.sub 43 41 40)) (.op (.store 11 2)))

theorem start_eval (base : m 49 = d) (right : m 41 = ↑(133*2^n : Nat))
    (left : m 40 = ↑(132*2^n : Nat)) (lo : 135*2^n ≤ d) (far : Addr H W (d+2)) :
    ∃ t, Eval H W start m t 6 ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 43 = ↑(2^n : Nat) ∧ t (d+2) = 0 ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ 2 → j ≠ 3 → j ≠ 43 → j ≠ d+2 → t j = m j) := by
  have pos := Nat.two_pow_pos n
  obtain ⟨s,ev,z,one,ptr,save⟩ := cursor_eval base (by omega) far
  have reg (i : Nat) (hi : i ≤ 43) : Addr H W i := far.down (by omega)
  have fit := far.down (j:=2^n) (by omega)
  let u := write s 43 (2^n : Nat)
  have e₁ := Eval.binary .sub (m:=s) (reg 43 (by decide)) (reg 41 (by decide))
    (reg 40 (by decide)) fit.data (by
      simp only [Bin.apply,save 41 (by decide) (by decide) (by decide),
        save 40 (by decide) (by decide) (by decide),right,left]
      omega)
  have e₂ := Eval.store (m:=u) (reg 11 (by decide)) (reg 2 (by decide)) far
    (show Data W 0 from (reg 0 (by decide)).data)
    (by simp [u,write,ptr]) (by simp [u,write,z])
  refine ⟨_,ev.seq (e₁.seq e₂),?_,?_,?_,write_same ..,?_⟩
  · simp [u,write,z]
  · simp [u,write,show 3 ≠ d+2 by omega,one]
  · simp [u,write,show 43 ≠ d+2 by omega]
  · intro j hj a b c e
    simp [u,write,c,e,save j a b (by omega)]

def decrement : Cmd := .op (.sub 43 43 3)

theorem decrement_eval (one : m 3 = 1) (key : m 43 = ↑(G+1 : Nat)) (regs : Addr H W 79)
    (fit : Addr H W G) :
    ∃ t, Eval H W decrement m t 1 ∧ t 43 = G ∧ (∀ j, j ≠ 43 → t j = m j) := by
  have reg := regs.down (j:=43) (by decide)
  have ev := Eval.binary .sub (m:=m) reg reg (regs.down (j:=3) (by decide)) fit.data
    (by simp [Bin.apply,key,one])
  exact ⟨_,ev,write_same ..,fun _ hj => write_other hj _ _⟩

def add : Cmd :=
  .seq cursor
  (.seq (.op (.load 12 11))
  (.seq (.op (.add 27 12 27)) (.op (.store 11 27))))

theorem add_eval (base : m 49 = d) (old : m (d+2) = A) (count : m 27 = C)
    (lo : 80 ≤ d) (far : Addr H W (d+2)) (fit : Data W (A : Int))
    (total : Data W ↑(A+C : Nat)) :
    ∃ t, Eval H W add m t 7 ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t (d+2) = ↑(A+C : Nat) ∧ t 27 = ↑(A+C : Nat) ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ 2 → j ≠ 3 → j ≠ 27 → j ≠ d+2 → t j = m j) := by
  obtain ⟨s,ev,z,one,ptr,save⟩ := cursor_eval base lo far
  have reg (i : Nat) (hi : i ≤ 27) : Addr H W i := far.down (by omega)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₂₇ := reg 27 (by decide)
  let u := write s 12 A
  let v := write u 27 (A+C : Nat)
  have e₁ := Eval.load r₁₂ r₁₁ far fit ptr ((save _ (by omega) (by omega) (by omega)).trans old)
  have e₂ := Eval.binary .add (m:=u) r₂₇ r₁₂ r₂₇ total
    (by simp [Bin.apply,u,write,save 27 (by decide) (by decide) (by decide),count])
  have e₃ := Eval.store (m:=v) r₁₁ r₂₇ far total (by simp [v,u,write,ptr]) (write_same ..)
  refine ⟨_,ev.seq (e₁.seq (e₂.seq e₃)),?_,?_,write_same ..,?_,?_⟩
  · simp [v,u,write,show d ≠ 0 by omega,z]
  · simp [v,u,write,show 3 ≠ d+2 by omega,one]
  · simp [v,write,show 27 ≠ d+2 by omega]
  · intro j hj a b c e
    simp [v,u,write,c,e,show j ≠ 12 by omega,save j a b (by omega)]

end MSSC.RAM.Flow.KeyK
