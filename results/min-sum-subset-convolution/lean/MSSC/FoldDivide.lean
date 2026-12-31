import MSSC.FoldDividePower

/-! Divide the scattered coefficients in place. The scatter identity
guarantees exact signed division at each destination. -/
namespace MSSC.RAM.Flow.FoldK

private def divideStep : Cmd :=
  .seq (.op (.load 13 10))
  (.seq (.op (.div 13 13 11))
  (.seq (.op (.store 10 13))
  (.seq (.op (.add 10 10 3))
        (.op (.sub 12 12 3)))))

def divideCmd (r : Nat) : Cmd :=
  .seq (denominatorCmd r)
  (.seq (.op (.add 10 27 2))
  (.seq (.op (.add 12 32 2))
        (.loop 12 2 divideStep)))

private theorem divideStep_eval {y N H W : Nat} {m : Mem} {c : Int}
    (one : m 3 = 1) (ptr : m 10 = y) (den : m 11 = c) (len : m 12 = ↑(N+1 : Nat))
    (lo : 64 ≤ y) (last : Addr H W (y+(N+1)))
    (src : Data W (m y)) (out : Data W (m y/c)) :
    ∃ t, Eval H W divideStep m t 5 ∧ t y = m y/c ∧
      t 10 = ↑(y+1 : Nat) ∧ t 12 = N ∧
      (∀ j, j < 10 ∨ j = 11 ∨ 13 < j → j ≠ y → t j = m j) := by
  have r₃ : Addr H W 3 := last.down (by omega)
  have r₁₀ : Addr H W 10 := last.down (by omega)
  have r₁₁ : Addr H W 11 := last.down (by omega)
  have r₁₂ : Addr H W 12 := last.down (by omega)
  have r₁₃ : Addr H W 13 := last.down (by omega)
  have addr : Addr H W y := last.down (by omega)
  have next : Addr H W (y+1) := last.down (by omega)
  have cnt : Addr H W N := last.down (by omega)
  let s₁ := write m 13 (m y)
  let s₂ := write s₁ 13 (m y/c)
  let s₃ := write s₂ y (m y/c)
  let s₄ := write s₃ 10 (y+1 : Nat)
  have load := Eval.load r₁₃ r₁₀ addr src ptr rfl
  have div := Eval.binary .div (m:=s₁) r₁₃ r₁₃ r₁₁ out (by simp [Bin.apply,s₁,write,den])
  have store := Eval.store (m:=s₂) r₁₀ r₁₃ addr out
    (by simp [s₂,s₁,write,ptr]) (write_same ..)
  have add := Eval.binary .add (m:=s₃) r₁₀ r₁₀ r₃ next.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,show 10 ≠ y by omega,show 3 ≠ y by omega,ptr,one])
  have sub := Eval.binary .sub (m:=s₄) r₁₂ r₁₂ r₃ cnt.data
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,show 12 ≠ y by omega,show 3 ≠ y by omega,len,one])
  refine ⟨_,load.seq (div.seq (store.seq (add.seq sub))),?_,?_,write_same ..,?_⟩
  · simp [s₄,s₃,write,show y ≠ 10 by omega,show y ≠ 12 by omega]
  · simp [s₄,write]
  · intro j hj away
    simp [s₄,s₃,s₂,s₁,write,away,show j ≠ 10 by omega,show j ≠ 12 by omega,
      show j ≠ 13 by omega]

private theorem divideLoop_eval {y N H W : Nat} {m : Mem} {c : Int}
    (zero : m 2 = 0) (one : m 3 = 1) (ptr : m 10 = y) (den : m 11 = c) (len : m 12 = N)
    (lo : 64 ≤ y) (last : Addr H W (y+N))
    (fits : ∀ i : Nat, i < N → Data W (m (y+i)) ∧ Data W (m (y+i)/c)) :
    ∃ t, Eval H W (.loop 12 2 divideStep) m t (7*N+1) ∧
      (∀ i : Nat, i < N → t (y+i) = m (y+i)/c) ∧
      (∀ j, j < 10 ∨ 13 < j → j < y ∨ y+N ≤ j → t j = m j) := by
  induction N generalizing y m with
  | zero =>
    exact ⟨m,.done (last.down (by omega)) (by omega),fun _ h => by omega,fun _ _ _ => rfl⟩
  | succ N ih =>
    obtain ⟨src,out⟩ := fits 0 (by omega)
    obtain ⟨u,step,first,up,un,keep⟩ := divideStep_eval one ptr den len lo last src out
    have uz := (keep 2 (by decide) (by omega)).trans zero
    have uo := (keep 3 (by decide) (by omega)).trans one
    have ud := (keep 11 (by decide) (by omega)).trans den
    have fresh (i : Nat) : u (y+1+i) = m (y+(i+1)) := by
      rw [keep _ (by omega) (by omega),show y+1+i = y+(i+1) by omega]
    obtain ⟨t,loop,res,frame⟩ := ih uz uo up ud un (by omega) (last.down (by omega))
      (fun i hi => by rw [fresh]; exact fits _ (by omega))
    rw [show 7*(N+1)+1 = 1+5+1+(7*N+1) by omega]
    refine ⟨_,.again (last.down (by omega)) (by omega) step (last.down (by omega))
      (Int.le_of_eq uz) loop,?_,fun j hj away =>
        (frame j hj (by omega)).trans (keep j (by omega) (by omega))⟩
    intro i hi
    cases i with
    | zero => exact (frame y (by omega) (by omega)).trans first
    | succ i =>
      rw [show y+(i+1) = y+1+i by omega,res i (by omega),fresh,show y+1+i = y+(i+1) by omega]

theorem divide_eval {r d Q y H W w : Nat} {m : Mem} {f g : Fin Q → Int}
    (zero : m 2 = 0) (one : m 3 = 1) (dst : m 27 = y)
    (digits : m 31 = d) (modulus : m 32 = Q)
    (pos : 0 < Q) (cap : Q ≤ r^d) (lo : 64 ≤ y) (last : Addr H W (y+Q))
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (bits : Cyclic.exponent r d w + Cyclic.widthConstant r + d + 4 ≤ W)
    (src : ∀ i : Fin Q, m (y+i.val) = (Cyclic.scatter pos (Cyclic.transformed r d f g).1)[i.val]) :
    ∃ t, Eval H W (divideCmd r) m t (4*d+7*Q+7) ∧
      (∀ i : Fin Q, t (y+i.val) = Cyclic.convolution f g i) ∧
      (∀ j, j < 10 ∨ 19 < j → j < y ∨ y+Q ≤ j → t j = m j) := by
  have r₂ : Addr H W 2 := last.down (by omega)
  have r₁₀ : Addr H W 10 := last.down (by omega)
  have r₁₂ : Addr H W 12 := last.down (by omega)
  have r₂₇ : Addr H W 27 := last.down (by omega)
  have r₃₂ : Addr H W 32 := last.down (by omega)
  have addr : Addr H W y := last.down (by omega)
  have count : Addr H W Q := last.down (by omega)
  obtain ⟨u,pow,den,keep⟩ := denominator_eval zero one digits (r₃₂.down (by decide)) bits
  let v := write u 10 y
  let s := write v 12 Q
  have copy := Eval.binary .add (m:=u) r₁₀ r₂₇ r₂ addr.data
    (by simp [Bin.apply,keep 27 (by decide),keep 2 (by decide),dst,zero])
  have num := Eval.binary .add (m:=v) r₁₂ r₃₂ r₂ count.data
    (by simp [Bin.apply,v,write,keep 32 (by decide),keep 2 (by decide),modulus,zero])
  have same (j : Nat) (hj : j < 10 ∨ 12 < j) : s j = m j := by
    simp [s,v,write,show j ≠ 10 by omega,show j ≠ 12 by omega,keep j hj]
  let c := (Cyclic.scale (Cyclic.degree r))^d
  have old (i : Fin Q) :
      s (y+i.val) = (Cyclic.scatter pos (Cyclic.transformed r d f g).1)[i.val] :=
    (same _ (by omega)).trans (src i)
  have result (i : Fin Q) : s (y+i.val)/c = (Cyclic.convolve r d pos f g)[i.val] := by
    rw [old,Cyclic.convolve,Vector.getElem_map]
  have fit (i : Nat) (hi : i < Q) : Data W (s (y+i)) ∧ Data W (s (y+i)/c) := by
    let a : Fin Q := ⟨i,hi⟩
    change Data W (s (y+a.val)) ∧ Data W (s (y+a.val)/c)
    rw [result,old]
    have bound := Cyclic.scatter_bound (r:=r) (d:=d) pos hf hg (.refl _) a
    exact ⟨Nat.le_trans (Kron.width_of_pow bound) (by omega),
      Nat.le_trans (Kron.width_of_pow (Cyclic.output_bound pos cap hf hg a)) (by omega)⟩
  obtain ⟨t,loop,out,frame⟩ := divideLoop_eval (c:=c)
    ((same 2 (by decide)).trans zero) ((same 3 (by decide)).trans one)
    (by simp [s,v,write]) (by simp [s,v,write,den,c]) (write_same ..) lo last fit
  rw [show 4*d+7*Q+7 = 4*d+4+(1+(1+(7*Q+1))) by omega]
  refine ⟨_,pow.seq (copy.seq (num.seq loop)),?_,fun j hj away =>
    (frame j (by omega) away).trans (same j (by omega))⟩
  intro i
  rw [out i.val i.isLt,result i,Cyclic.convolve_correct pos cap]

end MSSC.RAM.Flow.FoldK
