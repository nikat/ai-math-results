import MSSC.PackDenominator

/-! Prepare an output bank for the kernel, then divide every cell in
that bank in place. This avoids loading arbitrary uninitialized words. -/
namespace MSSC.RAM.Flow.NormalizeK
variable {H W n d y N : Nat} {m : Mem}

def transfer : Cmd := .seq (.op (.add 10 27 2)) (.op (.add 11 48 2))

def prepare := Cmd.seq transfer FoldK.clear

def normalize (d : Nat) := Cmd.seq (denominator d) (.seq transfer divide)

abbrev untouched (j : Nat) := j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 29

private theorem transfer_eval (z : m 2 = 0) (ptr : m 27 = y) (len : m 48 = N)
    (lo : 64 ≤ y) (high : Addr H W (y+N)) :
    ∃ t, Eval H W transfer m t 2 ∧ t 10 = y ∧ t 11 = N ∧
      ∀ j, j ≠ 10 → j ≠ 11 → t j = m j := by
  have reg (j : Nat) (h : j ≤ 48) : Addr H W j := high.down (by omega)
  let u := write m 10 (y : Int)
  have a := Eval.binary .add (m:=m) (reg 10 (by decide)) (reg 27 (by decide)) (reg 2 (by decide))
    (high.down (j:=y) (by omega)).data (by simp [Bin.apply,ptr,z])
  have b := Eval.binary .add (m:=u) (reg 11 (by decide)) (reg 48 (by decide)) (reg 2 (by decide))
    (high.down (j:=N) (by omega)).data (by simp [Bin.apply,u,write,len,z])
  refine ⟨_,a.seq b,by simp [u,write],write_same ..,?_⟩
  intro j a b
  simp [u,write,a,b]

theorem prepare_eval (z : m 2 = 0) (o : m 3 = 1) (ptr : m 27 = y) (len : m 48 = N)
    (lo : 64 ≤ y) (high : Addr H W (y+N)) :
    ∃ t, Eval H W prepare m t (5*N+3) ∧ (∀ i, i < N → Data W (t (y+i))) ∧
      ∀ j, j ≠ 10 → j ≠ 11 → j < y ∨ y+N ≤ j → t j = m j := by
  obtain ⟨u,run,p,q,keep⟩ := transfer_eval z ptr len lo high
  obtain ⟨t,fill,out,same⟩ := FoldK.clear_eval ((keep 2 (by decide) (by decide)).trans z)
    ((keep 3 (by decide) (by decide)).trans o) p q lo high
  rw [show 5*N+3=2+(5*N+1) by omega]
  refine ⟨t,run.seq fill,?_,fun j a b e => (same j a b e).trans (keep j a b)⟩
  intro i hi
  rw [out i hi]
  exact (high.down (j:=0) (by omega)).data

theorem normalize_eval (z : m 2 = 0) (o : m 3 = 1) (ptr : m 27 = y) (len : m 48 = N)
    (power : m 29 = n) (lo : 64 ≤ y) (high : Addr H W (y+N))
    (pos : 0 < n) (bits : d*n+n+2 ≤ W) (bound : ∀ i, i < N → Data W (m (y+i))) :
    ∃ t, Eval H W (normalize d) m t (7*N+4*n+6) ∧
      (∀ i, i < N → t (y+i) = m (y+i)/(2:Int)^(d*n)) ∧
      ∀ j, untouched j → j < y ∨ y+N ≤ j → t j = m j := by
  obtain ⟨u,a,g,keep⟩ := denominator_eval z o power (high.down (by omega)) pos bits
  have keepAt (j : Nat) (h : j < 10 ∨ j=27 ∨ j=48 ∨ 64 ≤ j) := keep j (by omega) (by omega) (by omega)
  obtain ⟨v,b,p,q,frame⟩ := transfer_eval ((keepAt 2 (by decide)).trans z)
    ((keepAt 27 (by decide)).trans ptr) ((keepAt 48 (by decide)).trans len) lo high
  have same (j : Nat) (hj : untouched j) : v j = m j :=
    (frame j hj.1 hj.2.1).trans (keep j hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2)
  obtain ⟨t,c,out,fix⟩ := divide_eval ((same 2 (by decide)).trans z) ((same 3 (by decide)).trans o)
    p q ((frame 12 (by decide) (by decide)).trans g) lo high (by
      intro i hi; rw [same _ (by unfold untouched; omega)]; exact bound i hi)
  rw [show 7*N+4*n+6=4*n+3+(2+(7*N+1)) by omega]
  refine ⟨t,a.seq (b.seq c),?_,fun j hj away =>
    (fix j hj.1 hj.2.1 hj.2.2.2.1 away).trans (same j hj)⟩
  intro i hi
  rw [out i hi,same _ (by unfold untouched; omega)]

end MSSC.RAM.Flow.NormalizeK
