import MSSC.ShapeBit

/-! Intersect two masks with the arithmetic RAM instructions. At
iteration i register 11 holds the weight of bit i, and register 6
holds the intersection modulo that weight. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W n M G i r : Nat} {m : Mem}

private theorem land_low (M G i : Nat) :
    (M &&& G) % 2^(i+1) = (M &&& G) % 2^i +
      2^i * (M.testBit i && G.testBit i).toNat := by
  rw [Nat.mod_pow_succ,←Nat.testBit_and,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one ((M &&& G) / 2^i) with e|e <;> simp [e]

private def landAdd : Cmd :=
  .seq (.op (.mul 16 14 15))
  (.seq (.op (.mul 16 11 16))
  (.seq (.op (.add 6 6 16))
  (.seq (.op (.mul 11 11 10))
        (.op (.sub 20 20 3)))))

private theorem landAdd_eval (one : m 3 = 1) (two : m 10 = 2)
    (weight : m 11 = ↑(2^i : Nat)) (rem : m 20 = ↑(r+1 : Nat))
    (acc : m 6 = ↑((M &&& G) % 2^i : Nat))
    (left : m 14 = if M.testBit i then 1 else 0)
    (right : m 15 = if G.testBit i then 1 else 0)
    (len : i+(r+1) = n) (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W landAdd m t 5 ∧ t 6 = ↑((M &&& G) % 2^(i+1) : Nat) ∧
      t 11 = ↑(2^(i+1) : Nat) ∧ t 20 = r ∧
      (∀ j, j ≠ 6 → (j < 11 ∨ 20 < j) → t j = m j) := by
  let d := (M.testBit i && G.testBit i).toNat
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ n)
  have small : (M &&& G) % 2^(i+1) ≤ 2^n :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))) power
  have prod : 2^i*d ≤ 2^n := by
    rw [land_low] at small
    exact Nat.le_trans (Nat.le_add_left ..) small
  have fit (j : Nat) (le : j ≤ 2^n) : Data W (j : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using le)) (by omega)
  have rd := regs.down (j:=16) (by decide)
  have ra := regs.down (j:=6) (by decide)
  have rwgt := regs.down (j:=11) (by decide)
  have rc := regs.down (j:=20) (by decide)
  let u := write m 16 d
  let v := write u 16 (2^i*d : Nat)
  let w := write v 6 ((M &&& G) % 2^(i+1) : Nat)
  let s := write w 11 (2^(i+1) : Nat)
  have e₁ := Eval.binary .mul (m:=m) rd (regs.down (j:=14) (by decide))
    (regs.down (j:=15) (by decide))
    (fit d (Nat.le_trans (Bool.toNat_le _) (Nat.two_pow_pos n))) (by
      rw [Bin.apply,left,right]
      unfold d
      cases M.testBit i <;> cases G.testBit i <;> rfl)
  have e₂ := Eval.binary .mul (m:=u) rd rwgt rd (fit _ prod)
    (by simp [Bin.apply,u,write,weight])
  have e₃ := Eval.binary .add (m:=v) ra ra rd (fit _ small)
    (by simp only [Bin.apply,v,u,write_same,write_other (by decide : 6 ≠ 16),acc,
      land_low M G i,Int.natCast_add]; rfl)
  have e₄ := Eval.binary .mul (m:=w) rwgt rwgt (regs.down (j:=10) (by decide))
    (fit _ power) (by simp [Bin.apply,w,v,u,write,weight,two,Nat.pow_succ])
  have e₅ := Eval.binary .sub (m:=s) rc rc (regs.down (j:=3) (by decide))
    (fit r (by have : n < 2^n := Nat.lt_two_pow_self; omega))
    (by simp [Bin.apply,s,w,v,u,write,rem,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,write_same ..,?_⟩
  · simp [s,w,write]
  · simp [s,write]
  · intro j hj away
    simp [s,w,v,u,write,hj,show j ≠ 11 by omega,show j ≠ 16 by omega,show j ≠ 20 by omega]

private def landStep : Cmd := .seq (bit 14 4) (.seq (bit 15 5) landAdd)

private theorem landStep_eval (one : m 3 = 1) (two : m 10 = 2)
    (left : m 4 = M) (right : m 5 = G)
    (weight : m 11 = ↑(2^i : Nat)) (rem : m 20 = ↑(r+1 : Nat))
    (acc : m 6 = ↑((M &&& G) % 2^i : Nat)) (len : i+(r+1) = n)
    (hm : M < 2^n) (hg : G < 2^n) (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W landStep m t 13 ∧ t 6 = ↑((M &&& G) % 2^(i+1) : Nat) ∧
      t 11 = ↑(2^(i+1) : Nat) ∧ t 20 = r ∧
      (∀ j, j ≠ 6 → (j < 11 ∨ 20 < j) → t j = m j) := by
  obtain ⟨u,e₁,a,save⟩ := bit_eval (dst:=14) two weight left (by decide) (by decide)
    (Nat.le_of_lt hm) bits regs
  have same (j : Nat) (hj : j < 12 ∨ 15 < j) := save j (by omega) (by omega) (by omega)
  obtain ⟨s,e₂,b,keep⟩ := bit_eval (dst:=15)
    ((same _ (by decide)).trans two) ((same _ (by decide)).trans weight)
    ((same _ (by decide)).trans right) (by decide) (by decide) (Nat.le_of_lt hg) bits regs
  have pass (j : Nat) (hj : j < 12 ∨ 15 < j) :=
    (keep j (by omega) (by omega) (by omega)).trans (same j hj)
  obtain ⟨t,e₃,val,w,r,fr⟩ := landAdd_eval
    ((pass _ (by decide)).trans one) ((pass _ (by decide)).trans two)
    ((pass _ (by decide)).trans weight) ((pass _ (by decide)).trans rem)
    ((pass _ (by decide)).trans acc) ((keep _ (by decide) (by decide) (by decide)).trans a)
    b len bits regs
  exact ⟨_,e₁.seq (e₂.seq e₃),val,w,r,
    fun j hj away => (fr j hj away).trans (pass _ (by omega))⟩

private def landLoop := Cmd.loop 20 2 landStep

private theorem landLoop_eval (z : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (left : m 4 = M) (right : m 5 = G)
    (weight : m 11 = ↑(2^i : Nat)) (rem : m 20 = r)
    (acc : m 6 = ↑((M &&& G) % 2^i : Nat)) (len : i+r = n)
    (hm : M < 2^n) (hg : G < 2^n) (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W landLoop m t (15*r+1) ∧ t 6 = ↑(M &&& G : Nat) ∧
      (∀ j, j ≠ 6 → (j < 11 ∨ 20 < j) → t j = m j) := by
  have rc := regs.down (j:=20) (by decide)
  induction r generalizing i m with
  | zero =>
    rw [Nat.add_zero] at len
    rw [len,Nat.mod_eq_of_lt (Nat.and_lt_two_pow M hg)] at acc
    exact ⟨m,.done rc (by simp [rem]),acc,fun _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨s,ev,val,w,lower,fr⟩ := landStep_eval one two left right weight rem acc len hm hg bits regs
    have same (j : Nat) (hj : j < 6 ∨ j = 10) := fr j (by omega) (by omega)
    have zero := (same _ (by decide)).trans z
    obtain ⟨t,run,out,save⟩ := ih zero ((same _ (by decide)).trans one)
      ((same _ (by decide)).trans two) ((same _ (by decide)).trans left)
      ((same _ (by decide)).trans right) w lower val (by omega)
    rw [show 15*(r+1)+1 = 1+13+1+(15*r+1) by omega]
    exact ⟨_,.again rc (by rw [rem]; omega) ev (regs.down (by decide))
      (Int.le_of_eq zero) run,out,fun j hj away => (save j hj away).trans (fr j hj away)⟩

/-- Intersect the masks in registers 4 and 5, placing the result in
register 6. The number of iterations is the dimension in register 0. -/
def land : Cmd :=
  .seq (.op (.add 6 2 2))
  (.seq (.op (.add 11 3 2))
  (.seq (.op (.add 20 0 2)) landLoop))

theorem land_eval (dim : m 0 = n) (z : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (left : m 4 = M) (right : m 5 = G) (hm : M < 2^n) (hg : G < 2^n)
    (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W land m t (15*n+4) ∧ t 6 = ↑(M &&& G : Nat) ∧
      (∀ j, j ≠ 6 → (j < 11 ∨ 20 < j) → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  have zero : Data W 0 := (regs.down (j:=0) (by decide)).data
  have unit : Data W 1 := (regs.down (j:=1) (by decide)).data
  have fit : Data W (n : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n)
      (by simpa using Nat.le_of_lt (Nat.lt_two_pow_self (n:=n)))) (by omega)
  let u := write m 6 0
  let v := write u 11 1
  let s := write v 20 n
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=6) (by decide)) r₂ r₂ zero
    (by simp [Bin.apply,z])
  have e₂ := Eval.binary .add (m:=u) (regs.down (j:=11) (by decide))
    (regs.down (j:=3) (by decide)) r₂ unit (by simp [Bin.apply,u,write,one,z])
  have e₃ := Eval.binary .add (m:=v) (regs.down (j:=20) (by decide))
    (regs.down (j:=0) (by decide)) r₂ fit (by simp [Bin.apply,v,u,write,dim,z])
  have fr (j : Nat) (hj : j ≠ 6) (away : j < 11 ∨ 20 < j) : s j = m j := by
    simp [s,v,u,write,hj,show j ≠ 11 by omega,show j ≠ 20 by omega]
  have same (j : Nat) (hj : j < 6 ∨ j = 10) := fr j (by omega) (by omega)
  obtain ⟨t,run,out,save⟩ := landLoop_eval (i:=0) (r:=n) ((same _ (by decide)).trans z)
    ((same _ (by decide)).trans one) ((same _ (by decide)).trans two)
    ((same _ (by decide)).trans left) ((same _ (by decide)).trans right)
    (by simp [s,v,write]) (write_same ..) (by simp [s,v,u,write]) (Nat.zero_add _) hm hg bits regs
  rw [show 15*n+4 = 1+(1+(1+(15*n+1))) by omega]
  exact ⟨_,e₁.seq (e₂.seq (e₃.seq run)),out,
    fun j hj away => (save j hj away).trans (fr j hj away)⟩

end MSSC.RAM.Flow.ShapeK
