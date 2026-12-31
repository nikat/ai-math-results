import MSSC.ReplayWidth

/-! The retry counter occupies one word after all current minima and
before the relocated inputs. Each invocation recovers its address from
the distance between consecutive axis arrays. -/
namespace MSSC.RAM.Flow.ReplayK
open Covering BundleK

variable {n β k q H W u : Nat} {f g h : Table n} {ρ : Roles} {m t : Mem}

def slot (n : Nat) := 16*2^n

theorem slot_kept (npos : 3 ≤ n) : axisKept n (slot n) := by
  have atLeast : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) npos
  unfold slot axisKept
  omega

theorem counter_prepared (rd : AxisK.Prepared β k q f g h ρ m) (npos : 3 ≤ n)
    (same : ∀ j, j ≠ 2 → j ≠ 4 → j ≠ 5 → j ≠ 10 → j ≠ slot n → t j = m j) :
    AxisK.Prepared β k q f g h ρ t := by
  have atLeast : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) npos
  have outside (j : Nat) (hj : j < 2 ∨ j = 8 ∨ j = 9 ∨ j = 32 ∨ 40 ≤ j ∧ j ≤ 42 ∨
      64+3*2^n ≤ j ∧ j < 64+6*2^n ∨ 128*2^n ≤ j) :=
    same j (by omega) (by omega) (by omega) (by omega) (by unfold slot; omega)
  have eq : AxisK.minima n t = AxisK.minima n m := by
    funext i
    exact outside (recordAddr n i.val) (by unfold recordAddr; have := i.isLt; omega)
  have curr : Refine.Current β k f g t := by
    refine ⟨rd.scaled.arrays.frame ?_, (outside 8 (by omega)).trans rd.scaled.left,
      (outside 9 (by omega)).trans rd.scaled.level, ?_⟩
    · intro i hi
      unfold Copy.Protected Pack.base at hi
      exact outside i (by omega)
    · change Convolution _ _ (AxisK.minima n t)
      rw [eq]
      exact rd.scaled.minima
  have start : Scale.start n = 130*2^n := by unfold Scale.start Pack.base; omega
  refine ⟨⟨curr,?_,?_⟩,eq.trans rd.height,
    ⟨(outside _ (by omega)).trans rd.head.x,(outside _ (by omega)).trans rd.head.y,
      (outside _ (by omega)).trans rd.head.z,(outside _ (by omega)).trans rd.head.bits⟩,
    ⟨fun i => (outside _ (by omega)).trans (rd.vals.left i),
      fun i => (outside _ (by omega)).trans (rd.vals.right i),
      fun i => (outside _ (by omega)).trans (rd.vals.target i)⟩⟩
  · intro i
    exact (outside _ (by omega)).trans (rd.scaled.lword i)
  · intro i
    exact (outside _ (by omega)).trans (rd.scaled.rword i)

private def address := Cmd.seq (.op (.sub 4 41 40))
  (.seq (.op (.literal 5 16)) (.op (.mul 4 5 4)))

private theorem address_eval (rd : AxisK.Prepared β k q f g h ρ m)
    (last : Addr H W (135*2^n)) :
    ∃ v, Eval H W address m v 3 ∧ v 4 = slot n ∧
      (∀ j, j ≠ 4 → j ≠ 5 → v j = m j) := by
  have pos := Nat.two_pow_pos n
  have reg (j : Nat) (hj : j ≤ 41) : Addr H W j := last.down (by omega)
  let a := write m 4 (2^n : Nat)
  let b := write a 5 16
  have e₁ := Eval.binary .sub (m:=m) (reg 4 (by decide))
    (reg 41 (by decide)) (reg 40 (by decide)) (last.down (j:=2^n) (by omega)).data
    (by simp [Bin.apply,rd.head.x,rd.head.y]; omega)
  have e₂ : Eval H W (.op (.literal 5 16)) a b 1 :=
    .op (.literal (reg 5 (by decide)) (reg 16 (by decide)).data)
  have e₃ := Eval.binary .mul (m:=b) (reg 4 (by decide))
    (reg 5 (by decide)) (reg 4 (by decide)) (last.down (j:=slot n) (by unfold slot; omega)).data
    (by simp [Bin.apply,b,a,write,slot])
  refine ⟨_,e₁.seq (e₂.seq e₃),write_same ..,?_⟩
  intro j h₁ h₂
  simp [b,a,write,h₁,h₂]

def initCount := Cmd.seq address
  (.seq (.op (.literal 5 3))
  (.seq (.op (.mul 10 5 0))
  (.seq (.op (.literal 5 1))
  (.seq (.op (.add 10 10 5))
        (.op (.store 4 10))))))

def decCount := Cmd.seq address
  (.seq (.op (.load 10 4))
  (.seq (.op (.literal 5 1))
  (.seq (.op (.sub 10 10 5))
  (.seq (.op (.store 4 10))
        (.op (.literal 2 0))))))

theorem initCount_eval (rd : AxisK.Prepared β k q f g h ρ m) (npos : 3 ≤ n)
    (last : Addr H W (135*2^n)) :
    ∃ t, Eval H W initCount m t 8 ∧ t 10 = rounds n ∧ t (slot n) = rounds n ∧
      AxisK.Prepared β k q f g h ρ t ∧
      (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 10 → j ≠ slot n → t j = m j) := by
  have pos : n < 2^n := Nat.lt_two_pow_self
  have hi : 10 < slot n := by unfold slot; omega
  have ptr := last.down (j:=slot n) (by unfold slot; omega)
  have reg (j : Nat) (hj : j ≤ 10) : Addr H W j := ptr.down (by omega)
  have fit := (last.down (j:=rounds n) (by unfold rounds; omega)).data
  obtain ⟨v,base,addr,save⟩ := address_eval rd last
  have dim := (save 0 (by decide) (by decide)).trans rd.scaled.arrays.size
  let a := write v 5 3
  let b := write a 10 (3*n : Nat)
  let c := write b 5 1
  let d := write c 10 (rounds n)
  let out := write d (slot n) (rounds n)
  have e₁ : Eval H W (.op (.literal 5 3)) v a 1 :=
    .op (.literal (reg 5 (by decide)) (reg 3 (by decide)).data)
  have e₂ := Eval.binary .mul (m:=a) (reg 10 (by decide)) (reg 5 (by decide))
    (reg 0 (by decide)) (last.down (j:=3*n) (by omega)).data
    (by simp [Bin.apply,a,write,dim])
  have e₃ : Eval H W (.op (.literal 5 1)) b c 1 :=
    .op (.literal (reg 5 (by decide)) (reg 1 (by decide)).data)
  have e₄ := Eval.binary .add (m:=c) (reg 10 (by decide)) (reg 10 (by decide))
    (reg 5 (by decide)) fit (by simp [Bin.apply,c,b,write,rounds])
  have e₅ := Eval.store (m:=d) (reg 4 (by decide)) (reg 10 (by decide)) ptr fit
    (by simp [d,c,b,a,write,addr]) (write_same ..)
  have keep (j : Nat) (h₁ : j ≠ 4) (h₂ : j ≠ 5) (h₃ : j ≠ 10) (h₄ : j ≠ slot n) :
      out j = m j := by
    simp [out,d,c,b,a,write,h₂,h₃,h₄,save j h₁ h₂]
  exact ⟨out,base.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))),
    by simp [out,d,write,show 10 ≠ slot n by omega],write_same ..,
    counter_prepared rd npos (fun j _ => keep j),keep⟩

theorem decCount_eval (rd : AxisK.Prepared β k q f g h ρ m) (npos : 3 ≤ n)
    (last : Addr H W (135*2^n)) (val : m (slot n) = ↑(u+1 : Nat)) (le : u+1 ≤ rounds n) :
    ∃ t, Eval H W decCount m t 8 ∧ t 10 = u ∧ t (slot n) = u ∧ t 2 = 0 ∧
      AxisK.Prepared β k q f g h ρ t ∧
      (∀ j, j ≠ 2 → j ≠ 4 → j ≠ 5 → j ≠ 10 → j ≠ slot n → t j = m j) := by
  have pos : n < 2^n := Nat.lt_two_pow_self
  have hi : 10 < slot n := by unfold slot; omega
  have ptr := last.down (j:=slot n) (by unfold slot; omega)
  have reg (j : Nat) (hj : j ≤ 10) : Addr H W j := ptr.down (by omega)
  have bound : u+1 ≤ 135*2^n := by unfold rounds at le; omega
  have fit := (last.down (j:=u) (by omega)).data
  obtain ⟨v,base,addr,save⟩ := address_eval rd last
  let a := write v 10 (u+1 : Nat)
  let b := write a 5 1
  let c := write b 10 u
  let d := write c (slot n) u
  let out := write d 2 0
  have e₁ := Eval.load (m:=v) (reg 10 (by decide)) (reg 4 (by decide)) ptr
    (last.down bound).data addr ((save _ (by omega) (by omega)).trans val)
  have e₂ : Eval H W (.op (.literal 5 1)) a b 1 :=
    .op (.literal (reg 5 (by decide)) (reg 1 (by decide)).data)
  have e₃ := Eval.binary .sub (m:=b) (reg 10 (by decide)) (reg 10 (by decide))
    (reg 5 (by decide)) fit (by simp [Bin.apply,b,a,write])
  have e₄ := Eval.store (m:=c) (reg 4 (by decide)) (reg 10 (by decide)) ptr fit
    (by simp [c,b,a,write,addr]) (write_same ..)
  have e₅ : Eval H W (.op (.literal 2 0)) d out 1 :=
    .op (.literal (reg 2 (by decide)) (reg 0 (by decide)).data)
  have keep (j : Nat) (h₀ : j ≠ 2) (h₁ : j ≠ 4) (h₂ : j ≠ 5) (h₃ : j ≠ 10)
      (h₄ : j ≠ slot n) : out j = m j := by
    simp [out,d,c,b,a,write,h₀,h₂,h₃,h₄,save j h₁ h₂]
  exact ⟨out,base.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))),
    by simp [out,d,c,write,show 10 ≠ slot n by omega],
    by simp [out,d,write,show slot n ≠ 2 by omega],
    write_same ..,counter_prepared rd npos keep,keep⟩

end MSSC.RAM.Flow.ReplayK
