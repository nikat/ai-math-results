import MSSC.RadixLayout

/-! Apply the in-place union product to the two encoded arrays and
restore the constants needed by the radix decoder. -/
namespace MSSC.RAM.Flow.Radix

def contract : Cmd :=
  .seq (.op (.add 10 43 2))
  (.seq (.op (.add 15 0 2))
  (.seq Butterfly.code
  (.seq (.op (.literal 2 0)) (.op (.literal 3 1)))))

theorem contract_eval {n β k H W : Nat} {m : Mem} {f g : Table n}
    (base : Base n k m) (pts : Pointers n m)
    (hx : Butterfly.Holds m (work n+2^n) (encoded β k f))
    (hy : Butterfly.Holds m (work n) (encoded β k g))
    (high : 256*2^n ≤ H) (bits : 3*n+2*payload n k+14 ≤ W) :
    ∃ t, Eval H W contract m t (Butterfly.cost n+4) ∧ Base n k t ∧ Pointers n t ∧
      Butterfly.Holds t (work n+2^n) (products β k f g) ∧
      (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j ∧ j < work n → t j = m j) := by
  have last := last_addr n high (W:=W) (by omega)
  have room := Pack.base_room n
  have far : 64 ≤ work n := by unfold work Scale.start; omega
  have pos := Nat.two_pow_pos n
  have src : Addr H W (work n) := last.down (by omega)
  have a₀ : Addr H W 0 := src.down (by omega)
  have a₂ : Addr H W 2 := src.down (by omega)
  have a₃ : Addr H W 3 := src.down (by omega)
  let s₁ := write m 10 (work n)
  let s := write s₁ 15 n
  have addr := Eval.binary .add (m:=m) (src.down (j:=10) (by omega))
    (src.down (j:=43) (by omega)) a₂ src.data (by simp [Bin.apply,pts.low,base.z])
  have dim := Eval.binary .add (m:=s₁) (src.down (j:=15) (by omega)) a₀ a₂
    (nat_data (e:=n) (by omega)) (by simp [Bin.apply,s₁,write,base.sz,base.z])
  have saved (j : Nat) (hj : j < 10 ∨ 22 < j) : s j = m j := by
    simp [s,s₁,write,show j ≠ 10 by omega,show j ≠ 15 by omega]
  obtain ⟨u,run,out,_,keep⟩ := Butterfly.code_eval (m:=s)
    (hx.frame (fun j _ _ => saved j (by omega))) (hy.frame (fun j _ _ => saved j (by omega)))
    (encoded_small β k f) (encoded_small β k g) (by simp [s,s₁,write])
    (write_same ..) far last (by omega)
  let v := write u 2 0
  let t := write v 3 1
  have zero : Eval H W (.op (.literal 2 0)) u v 1 := .op (.literal a₂ a₀.data)
  have one : Eval H W (.op (.literal 3 1)) v t 1 :=
    .op (.literal a₃ (src.down (j:=1) (by omega)).data)
  have restore (j : Nat) (a : j ≠ 2) (b : j ≠ 3) : t j = u j := by
    simp [t,v,write,a,b]
  have frame (j : Nat) (hj : j < 10 ∨ 22 < j) (lt : j < work n) : t j = m j := by
    by_cases a : j = 2
    · subst j
      simp [t,v,write,base.z]
    by_cases b : j = 3
    · subst j
      simp [t,base.o]
    rw [restore _ a b,keep _ (by omega) (Or.inl lt),saved _ hj]
  refine ⟨t,?_,base.frame (fun j hj => frame j (by omega) (by omega)),
    pts.frame (fun j _ _ => frame j (by omega) (by omega)),
    out.frame (fun j _ _ => restore j (by omega) (by omega)),
    fun j hj => frame j (by omega) (by omega)⟩
  rw [show Butterfly.cost n+4 = 1+(1+(Butterfly.cost n+(1+1))) by omega]
  exact addr.seq (dim.seq (run.seq (zero.seq one)))

end MSSC.RAM.Flow.Radix
