import MSSC.FlowRootLoop
import MSSC.FlowMagnitude
import MSSC.FlowSigns

/-! Recover two signed values from register 21. Only odd registers
below 25 are used. Unopened pairs and the destination pointer survive. -/
namespace MSSC.RAM.Flow.Pack
variable {H W w : Nat} {m t u : Mem} {x y : Int}

def Kept (j : Nat) := j % 2 = 0 ∨ j < 3 ∨ 25 ≤ j

def preparer : Cmd :=
  .seq (.op (.literal 3 0))
  (.seq (.op (.literal 5 1))
  (.seq (.op (.literal 7 2))
  (.seq (.op (.literal 23 4)) (.op (.div 9 21 23)))))

def decode : Cmd := .seq preparer (.seq Root.code (.seq magnitudes signs))

theorem prepare_eval (packed : m 21 = pair x y) (reg : Addr H W 23)
    (bits : 2*w+7 ≤ W) (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    ∃ t, Eval H W preparer m t 5 ∧ t 3 = 0 ∧ t 5 = 1 ∧ t 7 = 2 ∧
      t 9 = payload x y ∧ t 21 = pair x y ∧ (∀ i, Kept i → t i = m i) := by
  have short : Data W (payload x y) :=
    Nat.le_trans (Kron.width_of_pow (m:=2*w+5) (by
      rw [Int.natAbs_natCast]; exact Nat.le_of_lt (payload_small hx hy))) bits
  let s := write (write (write (write m 3 0) 5 1) 7 2) 23 4

  have a₉ : Addr H W 9 := reg.down (by decide)
  have a₂₁ : Addr H W 21 := reg.down (by decide)
  have div := Eval.binary .div (m:=s) a₉ a₂₁ reg short (by
    simp only [Bin.apply]
    rw [show s 21 = pair x y by simp [s,write,packed],show s 23 = 4 by simp [s],payload]
    have := pair_nonneg x y
    omega)
  have a : Eval H W (.op (.literal 3 0)) m (write m 3 0) 1 :=
    .op (.literal (reg.down (by decide)) (by change 2 ≤ W; omega))
  have b : Eval H W (.op (.literal 5 1)) (write m 3 0) (write (write m 3 0) 5 1) 1 :=
    .op (.literal (reg.down (by decide)) (by change 2 ≤ W; omega))
  have c : Eval H W (.op (.literal 7 2)) (write (write m 3 0) 5 1)
      (write (write (write m 3 0) 5 1) 7 2) 1 :=
    .op (.literal (reg.down (by decide)) (by change 3 ≤ W; omega))
  have d : Eval H W (.op (.literal 23 4)) (write (write (write m 3 0) 5 1) 7 2) s 1 :=
    .op (.literal reg (by change 4 ≤ W; omega))
  refine ⟨_,a.seq (b.seq (c.seq (d.seq div))),by simp [s,write],by simp [s,write],
    by simp [s,write],by simp,by simp [s,write,packed],?_⟩
  intro i hi
  unfold Kept at hi
  simp [s,write,show i ≠ 9 by omega,show i ≠ 23 by omega,show i ≠ 7 by omega,
    show i ≠ 5 by omega,show i ≠ 3 by omega]

theorem decode_eval (packed : m 21 = pair x y) (reg : Addr H W 23)
    (bits : 4*w+14 ≤ W) (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    ∃ t k, k ≤ 22*w+78 ∧ Eval H W decode m t k ∧ t 13 = x ∧ t 15 = y ∧
      t 3 = 0 ∧ t 5 = 1 ∧ (∀ i, Kept i → t i = m i) := by
  obtain ⟨s,init,z,o,two,arg,tag,f⟩ := prepare_eval packed reg (by omega) hx hy
  obtain ⟨u,k,cap,root,same,sq⟩ := Root.root_eval z o two arg (reg.down (by decide))
    (by omega) (payload_small hx hy)
  have get (i : Nat) (small : i < 11 ∨ i = 21) : u i = s i :=
    same i (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,mag,a,b,g⟩ := magnitudes_eval ((get 9 (by decide)).trans arg) sq reg
    (by omega) hx hy
  have read (i : Nat) (small : i < 11 ∨ i = 21) : v i = s i :=
    (g i (by omega) (by omega)).trans (get i small)
  obtain ⟨t,signs',x',y',h⟩ := signs_eval ((read 3 (by decide)).trans z)
    ((read 7 (by decide)).trans two) ((read 21 (by decide)).trans tag) a b reg
      (by omega) hx hy
  refine ⟨t,5+(k+(3+10)),by omega,init.seq (root.seq (mag.seq signs')),x',y',?_,?_,?_⟩
  · rw [h 3 (by decide) (by decide) (by decide) (by decide),read 3 (by decide),z]
  · rw [h 5 (by decide) (by decide) (by decide) (by decide),read 5 (by decide),o]
  · intro i hi
    have tgt := f i hi
    unfold Kept at hi
    rw [h i (by omega) (by omega) (by omega) (by omega),g i (by omega) (by omega),
      same i (by omega) (by omega) (by omega) (by omega) (by omega),tgt]

end MSSC.RAM.Flow.Pack
