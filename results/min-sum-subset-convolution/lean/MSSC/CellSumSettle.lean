import MSSC.CellSumAppend
import MSSC.CellSumAdjust
import MSSC.CellSumKeys

/-! Combine the positive payments and the signed report tape. The
only dense data needed by this suffix are two integers. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)


variable {a w D K G q L : Nat} (pay : Join.Label n → Nat) (keys : List (Join.Label n))
    (zs : List OrderK.Report)

def settle := Cmd.seq (.op (.add 30 30 25)) (.seq packTags (.seq (.op (.add 28 33 2)) adjust))

def settleTime (n w L C : Nat) := (15*n+22)*C+3+adjustTime w (L+C) C

theorem settle_eval
    (positive : ∀ l ∈ keys, 0 < pay l) (nd : keys.Nodup)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ keys) (bound : ∀ l ∈ keys, pay l ≤ 2^w)
    (large : 2*n ≤ w) (bits : w+7 ≤ W)
    (len : (keys.filter opened).length = L)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (field : m 4 = (mask F).val) (src : m 21 = q) (rem : m 25 = zs.length)
    (radix : m 28 = ↑(2^n : Nat)) (dst : m 29 = ↑(a+3*L : Nat))
    (base : m 33 = a) (size : m 30 = L)
    (digits : m 31 = w) (axis : Data W (m 32)) (modulus : Data W (m 46))
    (dense : m 35 = D) (kernel : m 36 = K) (pos : 0 < K)
    (left : OrderK.Raw m a ((keys.filter opened).map fun l => (cellIndex l,0,(pay l : Int))))
    (tape : OrderK.PairsTape m q zs)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)))
    (lo : 80 ≤ a) (sep : a+3*(L+zs.length) ≤ q) (last : Addr H W (q+2*zs.length))
    (far : Addr H W (a+12*(L+zs.length)+2*zs.length))
    (eq : D = K*G+(zs.map (costTag F opened pay)).sum)
    (fit : Data W (D : Int)) :
    ∃ t l, l ≤ settleTime n w L zs.length ∧ Eval H W settle m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = G ∧
      (∀ j, QuotaK.retained j → j < a ∨ a+12*(L+zs.length)+2*zs.length ≤ j → t j = m j) := by
  have reg (j : Nat) (hj : j < 80) : Addr H W j := far.down (by omega)
  let u := write m 30 (L+zs.length : Nat)
  have add := Eval.binary .add (m:=m) (reg 30 (by decide)) (reg 30 (by decide))
    (reg 25 (by decide)) (far.down (j:=L+zs.length) (by omega)).data
    (by simp [Bin.apply,size,rem])
  have same (j : Nat) (hj : j ≠ 30) : u j = m j := write_other hj _ _
  obtain ⟨x,fill,_,raw,fr⟩ := append_eval (F:=F) opened pay keys len
    ((same 0 (by decide)).trans dim)
    ((same 2 (by decide)).trans zero)
    ((same 3 (by decide)).trans one)
    ((same 10 (by decide)).trans two)
    ((same 4 (by decide)).trans field)
    ((same 21 (by decide)).trans src)
    ((same 25 (by decide)).trans rem)
    ((same 28 (by decide)).trans radix)
    ((same 29 (by decide)).trans dst)
    (OrderK.raw_congr left (fun j hj _ => same j (by omega)))
    (tape.congr (fun j hj _ => same j (by omega))) valid lo sep last (by omega)
  have pass (j : Nat) (hj : j < 5 ∨ 29 < j ∧ j < 80) :=
    fr j (by omega) (by omega) (by omega) (by omega) (by omega)
  have keep (j : Nat) (hj : j < 5 ∨ 30 < j ∧ j < 80) :=
    (pass j (by omega)).trans (same j (by omega))
  let y := write x 28 a
  have move := Eval.binary .add (m:=x) (reg 28 (by decide)) (reg 33 (by decide))
    (reg 2 (by decide)) (far.down (j:=a) (by omega)).data
    (by simp [Bin.apply,keep 33 (by decide),keep 2 (by decide),base,zero])
  have after (j : Nat) (hj : j < 5 ∨ 30 < j ∧ j < 80) : y j = m j :=
    (write_other (by omega : j ≠ 28) _ _).trans (keep j hj)
  have length := payRaw_length_of_eq F opened pay keys zs len
  have num : y 30 = ↑(payRaw F opened pay keys zs).length := by
    rw [length]; exact (write_other (by decide) _ _).trans ((pass 30 (by decide)).trans (write_same ..))
  obtain ⟨t,l,time,ev,z,o,ans,save⟩ := adjust_eval F opened pay keys zs positive nd cover bound
    large (by omega) ((after 2 (by decide)).trans zero) ((after 3 (by decide)).trans one)
    (a:=a) (write_same ..) num ((after 31 (by decide)).trans digits)
    (by rw [after 32 (by decide)]; exact axis) (by rw [after 46 (by decide)]; exact modulus)
    ((after 35 (by decide)).trans dense) ((after 36 (by decide)).trans kernel) pos lo
    (by rw [length]; exact far) (OrderK.raw_congr raw (fun j hj _ => write_other (by omega) _ _)) eq fit
  refine ⟨_,_,?_,add.seq (fill.seq (move.seq ev)),z,o,ans,?_⟩
  · rw [length] at time
    unfold settleTime
    omega
  · intro j hj out
    have allowed := hj
    unfold QuotaK.retained at allowed
    rw [save j hj (by rw [length]; exact out)]
    exact (write_other (by omega : j ≠ 28) _ _).trans ((fr j (by omega) (by omega)
      (by omega) (by omega) (by omega)).trans (same j (by omega)))

end MSSC.RAM.Flow.CellSumK
