import MSSC.WalkMarkRead

/-!
A residual at most one selects the corresponding flag immediately
after the minimum. Larger residuals perform no store. Each report
writes the same constant one, including repeated reports.
-/
namespace MSSC.RAM.Flow.Walk

private def report : Cmd :=
  .seq (.op (.add 17 17 3))
    (.seq (.op (.add 17 17 16)) (.op (.store 17 3)))

def mark : Cmd := .seq readDelta (.branch 18 2 .skip report)

private theorem report_eval {H W ptr : Nat} {d : Int} {m : Mem}
    (addr : Addr H W (ptr+2)) (reg : Addr H W 17) (o : m 3 = 1)
    (loc : m 17 = ptr) (value : m 16 = d) (lo : 0 ≤ d) (hi : d ≤ 1) :
    ∃ t, Eval H W report m t 3 ∧ ∀ j, j ≠ 17 →
      t j = if j = ptr+1+d.toNat then 1 else m j := by
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₁₆ : Addr H W 16 := reg.down (by decide)
  have one : Data W 1 := (reg.down (j:=1) (by decide)).data
  have start : Addr H W (ptr+1) := addr.down (by omega)
  have dst : Addr H W (ptr+1+d.toNat) := addr.down (by omega)
  let s := write m 17 (ptr+1 : Nat)
  let u := write s 17 (ptr+1+d.toNat : Nat)
  have e₁ := Eval.binary .add (m:=m) reg reg r₃ start.data (by simp [Bin.apply,loc,o])
  have e₂ := Eval.binary .add (m:=s) reg reg r₁₆ dst.data (by
    simp [Bin.apply,s,write,value,Int.toNat_of_nonneg lo])
  have e₃ := Eval.store (m:=u) reg r₃ dst one (write_same ..) (by simp [u,s,write,o])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_⟩
  intro j hj
  simp [u,s,write,hj]

theorem mark_eval {n β k H W : Nat} {f g : Table n} {m : Mem} {i a : Index n}
    (cur : Scale.Scaled β k f g m) (hk : k ≤ β) (ha : Valid i a)
    (z : m 2 = 0) (o : m 3 = 1)
    (lf : m 4 = ↑(Scale.start n)) (rg : m 5 = ↑(Scale.start n+2^n : Nat))
    (dest : m 6 = ↑(recordAddr n 0)) (stride : m 7 = 3)
    (x : m 14 = ↑a.val) (y : m 15 = ↑(other i a).val)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ u l, l ≤ 24 ∧ Eval H W mark m u l ∧ ∀ j, j < 16 ∨ 32 ≤ j →
      u j = if delta β k f g m i a ≤ 1 ∧
        j = recordAddr n i.val + 1 + (delta β k f g m i a).toNat then 1 else m j := by
  obtain ⟨t,ev,d,ptr,test,keep⟩ := readDelta_eval cur hk ha o lf rg dest stride x y high bits
  have last := Refine.end_addr n high (W:=W) (by omega)
  have r₁₈ : Addr H W 18 := last.down (by unfold recordAddr; omega)
  by_cases small : delta β k f g m i a ≤ 1
  · have bound : Addr H W (recordAddr n i.val+2) :=
      last.down (by unfold recordAddr; have := i.isLt; omega)
    obtain ⟨u,store,cell⟩ := report_eval bound (r₁₈.down (by decide))
      ((keep 3 (by decide)).trans o) ptr d (delta_nonneg cur ha) small
    refine ⟨u,16,by decide,ev.seq (.elseNonpos r₁₈ (by omega) store),?_⟩
    intro j hj
    rw [cell _ (by omega),keep _ hj]
    simp only [small,true_and]
  · have zero := (keep 2 (by decide)).trans z
    refine ⟨t,14,by decide,ev.seq (.thenPos r₁₈ (by omega) (.skip _)
      (r₁₈.down (by decide)) (by omega)),?_⟩
    intro j hj
    simp [keep _ hj,small]

end MSSC.RAM.Flow.Walk
