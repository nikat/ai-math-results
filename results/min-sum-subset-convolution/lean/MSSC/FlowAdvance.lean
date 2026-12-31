import MSSC.FlowCounts

/-! Advance all minima in place, then update the loop counters. The
counter subroutine may clobber every scratch register except 8 and 9. -/
namespace MSSC.RAM.Flow.Refine

variable {n β k H W : Nat} {m : Mem} {f g : Table n}

def tick : Cmd := .seq (.op (.sub 8 8 3)) (.op (.add 9 9 3))

def advance : Cmd := .seq seed (.seq sweep tick)

private theorem tick_eval (arr : Copy.Arrays β f g m)
    (minima : Convolution (pref β (k+1) f) (pref β (k+1) g)
      (fun i => m (recordAddr n i.val)))
    (left : m 8 = ↑(β-k : Nat)) (level : m 9 = ↑k) (z : m 2 = 0) (o : m 3 = 1)
    (hk : k < β) (reg : Addr H W 9) (bits : n+4*β+14 ≤ W) :
    ∃ t, Eval H W tick m t 2 ∧ Current β (k+1) f g t ∧ t 2 = 0 := by
  have safe (x : Nat) (le : x ≤ β) : Data W (x : Int) := by
    change x.log2+2 ≤ W
    have := Nat.log2_le_self x
    omega
  have r₈ : Addr H W 8 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  let u := write m 8 (↑(β-(k+1) : Nat))
  have dec := Eval.binary .sub (m:=m) r₈ r₈ r₃ (safe (β-(k+1)) (by omega)) (by
    simp only [Bin.apply,left,o]
    omega)
  have next := Eval.binary .add (m:=u) reg reg r₃ (safe (k+1) hk) (by
    simp [u,write,Bin.apply,level,o])
  have room := Pack.base_room n
  refine ⟨_,dec.seq next,⟨?_,by simp [write,u],write_same ..,?_⟩,by simp [write,u,z]⟩
  · exact (arr.write_free (i:=8) (by unfold Copy.Protected; omega) _).write_free
      (i:=9) (by unfold Copy.Protected; omega) _
  · intro i
    have far : 64 ≤ recordAddr n i.val := by unfold recordAddr; omega
    change MinimumOn _ _ (write u 9 _ (recordAddr n i.val))
    unfold u
    rw [write_other (show recordAddr n i.val ≠ 9 by omega),
        write_other (show recordAddr n i.val ≠ 8 by omega)]
    exact minima i

theorem advance_eval (cnt : Counts W β k f g m) (hk : k < β)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ t l, l ≤ 4*n+23+15*2^n ∧ Eval H W advance m t l ∧ Current β (k+1) f g t ∧
      t 2 = 0 := by
  have width : n+10 ≤ W := by omega
  obtain ⟨s,l,le,init,z,o,L,dst,two,three,keep⟩ := seed_eval cnt.arrays.size high width
  have regs : Regs s (2^n) (recordAddr n 0) := ⟨z,o,L,dst,two,three⟩
  have last := end_addr n high width
  have far : 64 ≤ recordAddr n 0 := by unfold recordAddr; omega
  have offset (i : Nat) : recordAddr n 0+3*i = recordAddr n i := by unfold recordAddr; omega
  rw [←offset] at last
  have ready (i : Nat) (hi : i < 2^n) : writable W s (recordAddr n 0 + 3*i) := by
    apply writable_congr (m:=m) (fun j hj => keep j (by omega))
    rw [offset]
    exact cnt.can_update (by omega) bits ⟨i,hi⟩
  obtain ⟨u,ev,r,vals,out⟩ := sweep_eval regs (by omega) last ready
  have room := Pack.base_room n
  have same (j : Nat) (hj : j < 2 ∨ j = 8 ∨ j = 9 ∨ Pack.base n ≤ j) : u j = m j := by
    rw [out j (by unfold Static; omega) (by unfold recordAddr; omega),keep j (by omega)]
  have arr : Copy.Arrays β f g u :=
    cnt.arrays.frame (fun j hj => same j (by unfold Copy.Protected at hj; omega))
  have mins : Convolution (pref β (k+1) f) (pref β (k+1) g)
      (fun i => u (recordAddr n i.val)) := by
    intro i
    have vi := vals i.val i.isLt
    rw [offset] at vi
    have eq (j : Nat) (h : 64 ≤ j) : s j = m j := keep _ (by omega)
    unfold newValue at vi
    have big : 64 ≤ recordAddr n i.val := by unfold recordAddr; omega
    rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)] at vi
    change MinimumOn _ _ (u (recordAddr n i.val))
    rw [vi]
    exact cnt.next_min (by omega) i
  obtain ⟨t,done,current,zero⟩ := tick_eval arr mins
    ((same 8 (by omega)).trans cnt.left) ((same 9 (by omega)).trans cnt.level)
    r.z r.one hk (last.down (by omega)) bits
  exact ⟨t,_,by omega,init.seq (ev.seq done),current,zero⟩

end MSSC.RAM.Flow.Refine
