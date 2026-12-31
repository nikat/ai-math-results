import MSSC.SliceState
import MSSC.SliceRows

/-! Load one group, write its column, and advance both cursors. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q s d L H W k w i r : Nat} {m t v : Mem}
  {M : Kron.Matrix p q} {f : Nat → Int}

theorem body_eval (free : Room H W s d L p q)
    (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ j, j < p*L → (f j).natAbs ≤ 2^w) (bits : 2*k+w+2 ≤ W)
    (src : Tape s (p*L) f m) (cur : Cursor s d L p i (r+1) m) (len : i+(r+1) = L) :
    ∃ t, Eval H W (body (rows M)) m t (q*(6*p+3)+4) ∧
      Cursor s d L p (i+1) r t ∧
      (∀ b : Fin q, t (d+(b.val*L+i)) = Kron.rotateSlice M L f (b.val*L+i)) ∧
      (∀ j, j < 10 ∨ j = 12 ∨ 19 < j → (∀ b : Fin q, j ≠ d+(b.val*L+i)) → t j = m j) := by
  have s₀ := free.src
  have d₀ := free.dst
  have endIn := Nat.mul_le_mul_left p (show i+1 ≤ L by omega)
  rw [Nat.mul_succ] at endIn
  have endOut := free.far
  have sep := free.sep
  rw [Nat.succ_mul] at endOut sep
  have reg := free.last.down (j:=19) (by omega)
  have r₂ := reg.down (j:=2) (by decide)
  have r₃ := reg.down (j:=3) (by decide)
  have a := reg.down (j:=10) (by decide)
  have b := reg.down (j:=11) (by decide)
  have c := reg.down (j:=13) (by decide)
  let y := write m 18 ((d+i : Nat) : Int)
  have init := Eval.binary .add (m:=m) (reg.down (j:=18) (by decide)) b r₂
    (endOut.down (j:=d+i) (by omega)).data (by simp [Bin.apply,cur.dst,cur.zero])
  have get (x : Fin p) : y (s+p*i+x.val) = f (p*i+x.val) := by
    rw [show s+p*i+x.val = s+(p*i+x.val) by omega,show y (s+(p*i+x.val)) =
      m (s+(p*i+x.val)) from write_other (i:=18) (by omega) _ _,src _ (by omega)]
  obtain ⟨u,exec,_,output,save⟩ :=
    rows_exact (m:=y) (d:=d+i) (s:=s+p*i) (L:=L) M
      (by simp [y,write,cur.src]) (write_same ..) (by simp [y,write,cur.stride])
      (by omega) (by omega) (free.last.down (by omega)) (endOut.down (by omega))
      (by omega) hp hc (fun x => by rw [get]; exact hv _ (by omega)) bits (by omega)
  have hold (j : Nat) (hj : j < 14 ∨ j = 19) : u j = m j :=
    (save j (by omega) (by intro x; omega)).trans (write_other (by omega) _ _)
  let v := write u 10 ((s+p*(i+1) : Nat) : Int)
  let x := write v 11 ((d+(i+1) : Nat) : Int)
  have inc := Eval.binary .add (m:=u) a a reg
    (free.last.down (j:=s+p*(i+1)) (by rw [Nat.mul_succ]; omega)).data
    (by simp [Bin.apply,hold 10 (by decide),hold 19 (by decide),cur.src,cur.step,
      Nat.mul_succ,Int.add_assoc])
  have inc' := Eval.binary .add (m:=v) b b r₃
    (endOut.down (j:=d+(i+1)) (by omega)).data
    (by simp [Bin.apply,v,write,hold 11 (by decide),hold 3 (by decide),
      cur.dst,cur.one,Int.add_assoc])
  have dec := Eval.binary .sub (m:=x) c c r₃ (endOut.down (j:=r) (by omega)).data
    (by simp [Bin.apply,x,v,write,hold 13 (by decide),hold 3 (by decide),cur.left,cur.one])
  rw [show q*(6*p+3)+4 = 1+(q*(6*p+3)+(1+(1+1))) by omega]
  refine ⟨_,init.seq (exec.seq (inc.seq (inc'.seq dec))),?_,?_,?_⟩
  · constructor <;> simp [x,v,write,hold 2 (by decide),hold 3 (by decide),hold 12 (by decide),
        hold 19 (by decide),cur.zero,cur.one,cur.stride,cur.step]
  · intro z
    have eq : d+(z.val*L+i) = d+i+z.val*L := by omega
    have adv : (write x 13 (r : Int)) (d+(z.val*L+i)) = u (d+(z.val*L+i)) := by
      simp [x,v,write,show d+(z.val*L+i) ≠ 13 by omega,show d+(z.val*L+i) ≠ 11 by omega,
        show d+(z.val*L+i) ≠ 10 by omega]
    rw [adv,eq,output,Kron.rotateSlice_eq _ _ (by omega)]
    exact congrArg (Kron.sigma p) (funext fun a => by rw [get])
  · intro j hj safe
    have su := save j (by omega) (fun z => by have := safe z; omega)
    simp [x,v,y,write,show j ≠ 10 by omega,show j ≠ 11 by omega,show j ≠ 13 by omega,
      su,show j ≠ 18 by omega]

end MSSC.RAM.Flow.SliceK
