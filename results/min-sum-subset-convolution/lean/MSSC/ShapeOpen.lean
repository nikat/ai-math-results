import MSSC.FlowStep

/-! Read the common mask and slice count, then locate the two
source tapes, two reduced descriptions, label tapes and raw records.
The reserved cell at d+2 is never read. -/
namespace MSSC.RAM.Flow.ShapeK

variable {n H W M G L d a b : Nat} {m : Mem}

def srcA (d : Nat) := d+3
def srcC (d L n : Nat) := srcA d+(3*L+n)
def descB (d L n : Nat) := srcC d L n+(3*L+n)

private def openHeader : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 10 2))
  (.seq (.op (.load 4 49))
  (.seq (.op (.add 5 43 2))
  (.seq (.op (.sub 31 41 40))
  (.seq (.op (.add 11 49 3))
  (.seq (.op (.load 26 11))
  (.seq (.op (.add 35 26 2)) (.op (.add 21 11 10))))))))))

private theorem openHeader_eval (ptr : m 49 = d) (mask : m d = M) (num : m (d+1) = L)
    (right : m 41 = ↑(133*2^n : Nat)) (left : m 40 = ↑(132*2^n : Nat))
    (key : m 43 = G) (lo : 135*2^n ≤ d) (hm : M < 2^n) (hg : G < 2^n)
    (size : Addr H W L) (last : Addr H W (d+3)) :
    ∃ t, Eval H W openHeader m t 10 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 10 = 2 ∧
      t 4 = M ∧ t 5 = G ∧ t 31 = ↑(2^n : Nat) ∧ t 21 = ↑(d+3 : Nat) ∧ t 26 = L ∧ t 35 = L ∧
      (∀ j, (j < 2 ∨ 5 < j) → j ≠ 10 → j ≠ 11 → j ≠ 21 → j ≠ 26 → j ≠ 31 →
        j ≠ 35 → t j = m j) := by
  have pos := Nat.two_pow_pos n
  have reg (i : Nat) (hi : i ≤ 79) : Addr H W i := last.down (by omega)
  have r₂ := reg 2 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₂₆ := reg 26 (by decide)
  have r₄₉ := reg 49 (by decide)
  have next : Addr H W (d+1) := last.down (by omega)
  let t₁ := write m 2 0
  let t₂ := write t₁ 3 1
  let t₃ := write t₂ 10 2
  let t₄ := write t₃ 4 M
  let t₅ := write t₄ 5 G
  let t₆ := write t₅ 31 (2^n : Nat)
  let t₇ := write t₆ 11 (d+1 : Nat)
  let t₈ := write t₇ 26 L
  let t₉ := write t₈ 35 L
  have e₁ : Eval H W (.op (.literal 2 0)) m t₁ 1 := .op (.literal r₂ (reg 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) t₁ t₂ 1 :=
    .op (.literal (reg 3 (by decide)) (reg 1 (by decide)).data)
  have e₃ : Eval H W (.op (.literal 10 2)) t₂ t₃ 1 := .op (.literal (reg 10 (by decide)) r₂.data)
  have held (j : Nat) (hj : 35 < j) : t₃ j = m j := by
    simp [t₃,t₂,t₁,write,show j ≠ 10 by omega,show j ≠ 3 by omega,show j ≠ 2 by omega]
  have e₄ := Eval.load (m:=t₃) (reg 4 (by decide)) r₄₉ (last.down (j:=d) (by omega))
    (last.down (j:=M) (by omega)).data ((held _ (by decide)).trans ptr)
    ((held _ (by omega)).trans mask)
  have e₅ := Eval.binary .add (m:=t₄) (reg 5 (by decide)) (reg 43 (by decide)) r₂
    (last.down (j:=G) (by omega)).data (by simp [Bin.apply,t₄,t₃,t₂,t₁,write,key])
  have e₆ := Eval.binary .sub (m:=t₅) (reg 31 (by decide)) (reg 41 (by decide))
    (reg 40 (by decide)) (last.down (j:=2^n) (by omega)).data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,right,left]; omega)
  have e₇ := Eval.binary .add (m:=t₆) r₁₁ r₄₉ (reg 3 (by decide)) next.data
    (by simp [Bin.apply,t₆,t₅,t₄,t₃,t₂,t₁,write,ptr])
  have read : t₇ (d+1) = L := by
    simp [t₇,t₆,t₅,t₄,write,show d+1 ≠ 11 by omega,show d+1 ≠ 31 by omega,
      show d+1 ≠ 5 by omega,show d+1 ≠ 4 by omega,held (d+1) (by omega),num]
  have e₈ := Eval.load (m:=t₇) r₂₆ r₁₁ next size.data (write_same ..) read
  have e₉ := Eval.binary .add (m:=t₈) (reg 35 (by decide)) r₂₆ r₂ size.data
    (by simp [Bin.apply,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write])
  have e₁₀ := Eval.binary .add (m:=t₉) (reg 21 (by decide)) r₁₁ (reg 10 (by decide)) last.data
    (by simp [Bin.apply,t₉,t₈,t₇,t₆,t₅,t₄,t₃,write]; omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq (e₉.seq e₁₀)))))))),
    ?_,?_,?_,?_,?_,?_,write_same ..,?_,?_,?_⟩
  · simp [t₉,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write]
  · simp [t₉,t₈,t₇,t₆,t₅,t₄,t₃,t₂,write]
  · simp [t₉,t₈,t₇,t₆,t₅,t₄,t₃,write]
  · simp [t₉,t₈,t₇,t₆,t₅,t₄,write]
  · simp [t₉,t₈,t₇,t₆,t₅,write]
  · simp [t₉,t₈,t₇,t₆,write]
  · simp [t₉,t₈,write]
  · simp [t₉,write]
  · intro j hj j₁₀ j₁₁ j₂₁ j₂₆ j₃₁ j₃₅
    simp [t₉,t₈,t₇,t₆,t₅,t₄,t₃,t₂,t₁,write,j₁₀,j₁₁,j₂₁,j₂₆,j₃₁,j₃₅,
      show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega]

private def openSources : Cmd :=
  .seq (.op (.literal 11 3))
  (.seq (.op (.mul 12 11 26))
  (.seq (.op (.add 12 12 0))
  (.seq (.op (.add 33 21 12))
  (.seq (.op (.add 25 33 12)) (.op (.add 47 25 2))))))

private theorem openSources_eval (z : m 2 = 0) (dim : m 0 = n) (len : m 26 = L) (ptr : m 21 = a)
    (lo : 80 ≤ a) (last : Addr H W (a+(3*L+n)+(3*L+n))) :
    ∃ t, Eval H W openSources m t 6 ∧ t 11 = 3 ∧ t 12 = ↑(3*L+n : Nat) ∧
      t 33 = ↑(a+(3*L+n) : Nat) ∧ t 25 = ↑(a+(3*L+n)+(3*L+n) : Nat) ∧
      t 47 = ↑(a+(3*L+n)+(3*L+n) : Nat) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → j ≠ 25 → j ≠ 33 → j ≠ 47 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := last.down (by omega)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₃₃ := reg 33 (by decide)
  have r₂₅ := reg 25 (by decide)
  let t₁ := write m 11 3
  let t₂ := write t₁ 12 (3*L : Nat)
  let t₃ := write t₂ 12 (3*L+n : Nat)
  let t₄ := write t₃ 33 (a+(3*L+n) : Nat)
  let t₅ := write t₄ 25 (a+(3*L+n)+(3*L+n) : Nat)
  have e₁ : Eval H W (.op (.literal 11 3)) m t₁ 1 := .op (.literal r₁₁ (reg 3 (by decide)).data)
  have e₂ := Eval.binary .mul (m:=t₁) r₁₂ r₁₁ (reg 26 (by decide))
    (last.down (j:=3*L) (by omega)).data (by simp [Bin.apply,t₁,write,len])
  have e₃ := Eval.binary .add (m:=t₂) r₁₂ r₁₂ (reg 0 (by decide))
    (last.down (j:=3*L+n) (by omega)).data (by simp [Bin.apply,t₂,t₁,write,dim])
  have e₄ := Eval.binary .add (m:=t₃) r₃₃ (reg 21 (by decide)) r₁₂
    (last.down (j:=a+(3*L+n)) (by omega)).data (by simp [Bin.apply,t₃,t₂,t₁,write,ptr])
  have e₅ := Eval.binary .add (m:=t₄) r₂₅ r₃₃ r₁₂ last.data (by simp [Bin.apply,t₄,t₃,write])
  have e₆ := Eval.binary .add (m:=t₅) (reg 47 (by decide)) r₂₅ (reg 2 (by decide)) last.data
    (by simp [Bin.apply,t₅,t₄,t₃,t₂,t₁,write,z])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,?_,write_same ..,?_⟩
  · simp [t₅,t₄,t₃,t₂,t₁,write]
  · simp [t₅,t₄,t₃,write]
  · simp [t₅,t₄,write]
  · simp [t₅,write]
  · intro j j₁₁ j₁₂ j₂₅ j₃₃ j₄₇
    simp [t₅,t₄,t₃,t₂,t₁,write,j₁₁,j₁₂,j₂₅,j₃₃,j₄₇]

private def openOutputs : Cmd :=
  .seq (.op (.add 13 12 11))
  (.seq (.op (.add 34 25 13))
  (.seq (.op (.add 30 34 13))
  (.seq (.op (.add 14 31 31))
  (.seq (.op (.add 14 14 14)) (.op (.add 28 30 14))))))

private theorem openOutputs_eval (three : m 11 = 3) (stride : m 12 = ↑(3*L+n : Nat))
    (base : m 25 = b) (len : m 31 = ↑(2^n : Nat)) (lo : 80 ≤ b)
    (last : Addr H W (b+2*(3*L+n+3)+4*2^n)) :
    ∃ t, Eval H W openOutputs m t 6 ∧ t 34 = ↑(b+(3*L+n+3) : Nat) ∧
      t 30 = ↑(b+2*(3*L+n+3) : Nat) ∧ t 28 = ↑(b+2*(3*L+n+3)+4*2^n : Nat) ∧
      (∀ j, j ≠ 13 → j ≠ 14 → j ≠ 28 → j ≠ 30 → j ≠ 34 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := last.down (by omega)
  have r₁₃ := reg 13 (by decide)
  have r₁₄ := reg 14 (by decide)
  have r₃₀ := reg 30 (by decide)
  have r₃₁ := reg 31 (by decide)
  have r₃₄ := reg 34 (by decide)
  let t₁ := write m 13 (3*L+n+3 : Nat)
  let t₂ := write t₁ 34 (b+(3*L+n+3) : Nat)
  let t₃ := write t₂ 30 (b+2*(3*L+n+3) : Nat)
  let t₄ := write t₃ 14 (2*2^n : Nat)
  let t₅ := write t₄ 14 (4*2^n : Nat)
  have e₁ := Eval.binary .add (m:=m) r₁₃ (reg 12 (by decide)) (reg 11 (by decide))
    (last.down (j:=3*L+n+3) (by omega)).data (by simp [Bin.apply,stride,three])
  have e₂ := Eval.binary .add (m:=t₁) r₃₄ (reg 25 (by decide)) r₁₃
    (last.down (j:=b+(3*L+n+3)) (by omega)).data (by simp [Bin.apply,t₁,write,base])
  have e₃ := Eval.binary .add (m:=t₂) r₃₀ r₃₄ r₁₃
    (last.down (j:=b+2*(3*L+n+3)) (by omega)).data (by simp [Bin.apply,t₂,t₁,write]; omega)
  have e₄ := Eval.binary .add (m:=t₃) r₁₄ r₃₁ r₃₁
    (last.down (j:=2*2^n) (by omega)).data (by simp [Bin.apply,t₃,t₂,t₁,write,len]; omega)
  have e₅ := Eval.binary .add (m:=t₄) r₁₄ r₁₄ r₁₄
    (last.down (j:=4*2^n) (by omega)).data (by simp [Bin.apply,t₄]; omega)
  have e₆ := Eval.binary .add (m:=t₅) (reg 28 (by decide)) r₃₀ r₁₄ last.data
    (by simp [Bin.apply,t₅,t₄,t₃,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,write_same ..,?_⟩
  · simp [t₅,t₄,t₃,t₂,write]
  · simp [t₅,t₄,t₃,write]
  · intro j j₁₃ j₁₄ j₂₈ j₃₀ j₃₄
    simp [t₅,t₄,t₃,t₂,t₁,write,j₁₃,j₁₄,j₂₈,j₃₀,j₃₄]

def prologue := Cmd.seq openHeader (.seq openSources openOutputs)

def openSafe (j : Nat) : Prop :=
  (j < 2 ∨ 5 < j) ∧ (j < 10 ∨ 14 < j) ∧ j ≠ 21 ∧ j ≠ 25 ∧ j ≠ 26 ∧ j ≠ 28 ∧
    j ≠ 30 ∧ j ≠ 31 ∧ j ≠ 33 ∧ j ≠ 34 ∧ j ≠ 35 ∧ j ≠ 47

instance (j : Nat) : Decidable (openSafe j) := by unfold openSafe; infer_instance

theorem prologue_eval (ptr : m 49 = d) (mask : m d = M) (num : m (d+1) = L) (dim : m 0 = n)
    (right : m 41 = ↑(133*2^n : Nat)) (left : m 40 = ↑(132*2^n : Nat))
    (key : m 43 = G) (lo : 135*2^n ≤ d) (hm : M < 2^n) (hg : G < 2^n)
    (last : Addr H W (descB d L n+2*(3*L+n+3)+4*2^n)) :
    ∃ t, Eval H W prologue m t 22 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 10 = 2 ∧ t 4 = M ∧ t 5 = G ∧
      t 31 = ↑(2^n : Nat) ∧ t 21 = ↑(srcA d) ∧ t 33 = ↑(srcC d L n) ∧
      t 25 = ↑(descB d L n) ∧ t 47 = ↑(descB d L n) ∧ t 26 = L ∧ t 35 = L ∧
      t 34 = ↑(descB d L n+(3*L+n+3) : Nat) ∧ t 30 = ↑(descB d L n+2*(3*L+n+3) : Nat) ∧
      t 28 = ↑(descB d L n+2*(3*L+n+3)+4*2^n : Nat) ∧ (∀ j, openSafe j → t j = m j) := by
  have pos := Nat.two_pow_pos n
  unfold descB srcC srcA at last
  obtain ⟨u,e₁,z,one,two,mv,gv,pow,source,len,again,h₁⟩ :=
    openHeader_eval ptr mask num right left key lo hm hg (last.down (by omega)) (last.down (by omega))
  have dim' : u 0 = n :=
    (h₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim
  obtain ⟨v,e₂,three,stride,other,b₁,b₂,h₂⟩ := openSources_eval z dim' len source
    (by omega) (last.down (by omega))
  have pow' : v 31 = ↑(2^n : Nat) :=
    (h₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans pow
  obtain ⟨t,e₃,dst,labels,raw,h₃⟩ := openOutputs_eval three stride b₁ pow' (by omega) last
  have endKeep (j : Nat) (hj : j < 13 ∨ 14 < j) (ha : j ≠ 28) (hb : j ≠ 30) (hc : j ≠ 34) :=
    h₃ j (by omega) (by omega) ha hb hc
  have keep (j : Nat) (hj : j < 11 ∨ j = 21 ∨ j = 26 ∨ j = 31 ∨ j = 35) : t j = u j :=
    (endKeep j (by omega) (by omega) (by omega) (by omega)).trans
      (h₂ j (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨_,e₁.seq (e₂.seq e₃),(keep 2 (by decide)).trans z,(keep 3 (by decide)).trans one,
    (keep 10 (by decide)).trans two,(keep 4 (by decide)).trans mv,(keep 5 (by decide)).trans gv,
    (keep 31 (by decide)).trans pow,(keep 21 (by decide)).trans source,
    (endKeep 33 (by decide) (by decide) (by decide) (by decide)).trans other,
    (endKeep 25 (by decide) (by decide) (by decide) (by decide)).trans b₁,
    (endKeep 47 (by decide) (by decide) (by decide) (by decide)).trans b₂,
    (keep 26 (by decide)).trans len,(keep 35 (by decide)).trans again,dst,labels,raw,?_⟩
  intro j hj
  unfold openSafe at hj
  exact (endKeep j (by omega) (by omega) (by omega) (by omega)).trans
    ((h₂ j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (h₁ j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

end MSSC.RAM.Flow.ShapeK
