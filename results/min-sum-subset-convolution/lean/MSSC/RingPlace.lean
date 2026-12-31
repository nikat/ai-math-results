import MSSC.RingRoom

/-! Contiguous allocation of the four scratch buffers and four main
buffers. Register 49 points to the first buffer and registers 47 and
48 hold the two capacities. Each buffer includes a second interval
of equal size for pointer motion. -/
namespace MSSC.RAM.Flow.RingK

open SliceK

variable {H W x V R n : Nat} {m t : Mem}

theorem consecutive (start : 80 ≤ x) (last : Addr H W (x+8*R)) :
    Quartet H W x (x+2*R) (x+4*R) (x+6*R) R := by
  have pair (a b : Nat) (first : x ≤ a) (sep : a+2*R ≤ b) (bound : b ≤ x+6*R) :
      Buffers H W a b R :=
    ⟨by omega,by omega,last.down (by omega),last.down (by omega),.inl sep⟩
  refine ⟨pair _ _ (by omega) (by omega) (by omega),
    pair _ _ (by omega) (by omega) (by omega),?_⟩
  intro a b ha hb
  exact pair _ _ (by omega) (by omega) (by omega)

theorem place_layout (start : 80 ≤ x) (last : Addr H W (x+8*V+8*R)) :
    Scratch H W x (x+2*V) (x+4*V) (x+6*V) V ∧
    Quartet H W (x+8*V) (x+8*V+2*R) (x+8*V+4*R) (x+8*V+6*R) R ∧
    x+6*V+2*V ≤ x+8*V ∧ x+6*V+2*V ≤ x+8*V+2*R ∧
    x+6*V+2*V ≤ x+8*V+4*R ∧ x+6*V+2*V ≤ x+8*V+6*R :=
  ⟨⟨consecutive start (last.down (by omega)),start,by omega,by omega,by omega⟩,
    consecutive (by omega) last,by omega,by omega,by omega,by omega⟩

def place : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.add 64 49 2))
  (.seq (.op (.add 10 47 47))
  (.seq (.op (.add 65 64 10))
  (.seq (.op (.add 66 65 10))
  (.seq (.op (.add 67 66 10))
  (.seq (.op (.add 26 67 10))
  (.seq (.op (.add 10 48 48))
  (.seq (.op (.add 27 26 10))
  (.seq (.op (.add 28 27 10))
        (.op (.add 30 28 10))))))))))))

abbrev placeSafe (j : Nat) :=
  j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 10 ∧ j ≠ 26 ∧ j ≠ 27 ∧ j ≠ 28 ∧ j ≠ 30 ∧
    j ≠ 64 ∧ j ≠ 65 ∧ j ≠ 66 ∧ j ≠ 67

theorem place_eval (base : m 49 = x) (scratch : m 47 = V) (main : m 48 = R)
    (power : m 29 = n) (start : 80 ≤ x) (last : Addr H W (x+8*V+8*R)) :
    ∃ t, Eval H W place m t 12 ∧
      Pointers x (x+2*V) (x+4*V) (x+6*V) t ∧
      Inputs (x+8*V) (x+8*V+2*R) (x+8*V+4*R) (x+8*V+6*R) n t ∧
      (∀ j, placeSafe j → t j = m j) := by
  have lo (j : Nat) (hj : j ≤ 79) : Addr H W j := last.down (by omega)
  have size (j : Nat) (hj : j ≤ x+8*V+8*R) : Data W (j : Int) := (last.down hj).data
  let a := write m 2 0
  let b := write a 3 1
  let c := write b 64 x
  let d := write c 10 (2*V : Nat)
  let e := write d 65 (x+2*V : Nat)
  let f := write e 66 (x+4*V : Nat)
  let g := write f 67 (x+6*V : Nat)
  let h := write g 26 (x+8*V : Nat)
  let i := write h 10 (2*R : Nat)
  let j := write i 27 (x+8*V+2*R : Nat)
  let k := write j 28 (x+8*V+4*R : Nat)
  let l := write k 30 (x+8*V+6*R : Nat)
  have e₁ : Eval H W (.op (.literal 2 0)) m a 1 :=
    .op (.literal (lo 2 (by decide)) (lo 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) a b 1 :=
    .op (.literal (lo 3 (by decide)) (lo 1 (by decide)).data)
  have e₃ := Eval.binary .add (m:=b) (lo 64 (by decide)) (lo 49 (by decide)) (lo 2 (by decide))
    (size x (by omega)) (by simp [Bin.apply,b,a,write,base])
  have e₄ := Eval.binary .add (m:=c) (lo 10 (by decide)) (lo 47 (by decide)) (lo 47 (by decide))
    (size (2*V) (by omega)) (by simp [Bin.apply,c,b,a,write,scratch]; omega)
  have e₅ := Eval.binary .add (m:=d) (lo 65 (by decide)) (lo 64 (by decide)) (lo 10 (by decide))
    (size (x+2*V) (by omega)) (by simp [Bin.apply,d,c,write])
  have e₆ := Eval.binary .add (m:=e) (lo 66 (by decide)) (lo 65 (by decide)) (lo 10 (by decide))
    (size (x+4*V) (by omega)) (by simp [Bin.apply,e,d,write]; omega)
  have e₇ := Eval.binary .add (m:=f) (lo 67 (by decide)) (lo 66 (by decide)) (lo 10 (by decide))
    (size (x+6*V) (by omega)) (by simp [Bin.apply,f,e,d,write]; omega)
  have e₈ := Eval.binary .add (m:=g) (lo 26 (by decide)) (lo 67 (by decide)) (lo 10 (by decide))
    (size (x+8*V) (by omega)) (by simp [Bin.apply,g,f,e,d,write]; omega)
  have e₉ := Eval.binary .add (m:=h) (lo 10 (by decide)) (lo 48 (by decide)) (lo 48 (by decide))
    (size (2*R) (by omega)) (by simp [Bin.apply,h,g,f,e,d,c,b,a,write,main]; omega)
  have e₁₀ := Eval.binary .add (m:=i) (lo 27 (by decide)) (lo 26 (by decide)) (lo 10 (by decide))
    (size (x+8*V+2*R) (by omega)) (by simp [Bin.apply,i,h,write])
  have e₁₁ := Eval.binary .add (m:=j) (lo 28 (by decide)) (lo 27 (by decide)) (lo 10 (by decide))
    (size (x+8*V+4*R) (by omega)) (by simp [Bin.apply,j,i,write]; omega)
  have e₁₂ := Eval.binary .add (m:=k) (lo 30 (by decide)) (lo 28 (by decide)) (lo 10 (by decide))
    (size (x+8*V+6*R) (by omega)) (by simp [Bin.apply,k,j,i,write]; omega)
  have saved (r : Nat) (hr : placeSafe r) : l r = m r := by
    obtain ⟨w₂,w₃,w₁₀,w₂₆,w₂₇,w₂₈,w₃₀,w₆₄,w₆₅,w₆₆,w₆₇⟩ := hr
    simp [l,k,j,i,h,g,f,e,d,c,b,a,write,w₂,w₃,w₁₀,w₂₆,w₂₇,w₂₈,w₃₀,w₆₄,w₆₅,w₆₆,w₆₇]
  refine ⟨l, e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq
    (e₉.seq (e₁₀.seq (e₁₁.seq e₁₂)))))))))),?_,?_,saved⟩
  · simp [Pointers,l,k,j,i,h,g,f,e,d,c,write]
  · simp [Inputs,l,k,j,i,h,g,f,e,d,c,b,a,write,power]

end MSSC.RAM.Flow.RingK
