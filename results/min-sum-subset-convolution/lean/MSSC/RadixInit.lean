import MSSC.RadixInitPointers

/-! Compute the radix and its exponent spacing on the RAM. No table
values are needed during initialization. -/
namespace MSSC.RAM.Flow.Radix

private def storePower (i j dst : Nat) : Cmd :=
  .seq (.op (.add 33 i j))
  (.seq power (.op (.add dst 34 2)))

def initCode : Cmd :=
  .seq initPointers
  (.seq (.op (.add 5 0 0))
  (.seq (.op (.add 5 5 3))
  (.seq (storePower 5 2 32) (storePower 9 4 6))))

variable {n k H W : Nat} {m : Mem}

private theorem storePower_eval {i j dst e : Nat}
    (z : m 2 = 0) (o : m 3 = 1) (ex : m i + m j = ↑e)
    (reg : Addr H W 34) (hi : i ≤ 34) (hj : j ≤ 34) (hd : dst ≤ 34)
    (ne : dst ≠ 4) (bits : e+4 ≤ W) :
    ∃ t, Eval H W (storePower i j dst) m t (4*e+7) ∧ t dst = (2:Int)^e ∧ t 4 = 2 ∧
      (∀ r, r ≠ 4 → r ≠ 7 → r ≠ 33 → r ≠ 34 → r ≠ dst → t r = m r) := by
  let s := write m 33 e
  have add := Eval.binary .add (m:=m) (reg.down (j:=33) (by decide))
    (reg.down hi) (reg.down hj) (nat_data (e:=e) (by omega)) ex
  obtain ⟨u,ev,two,out,keep⟩ := power_eval (m:=s) (by simp [s,write,z])
    (by simp [s,write,o]) (write_same ..) reg bits
  have fit : Data W ((2:Int)^e) := by
    have small : ((2:Int)^e).natAbs ≤ 2^e := by rw [Int.natAbs_pow]; exact Nat.le_refl _
    exact Nat.le_trans (Kron.width_of_pow small) (by omega)
  have store := Eval.binary .add (m:=u) (reg.down hd) reg (reg.down (j:=2) (by decide)) fit
    (by simp [Bin.apply,out,keep 2 (by decide) (by decide) (by decide),s,write,z])
  rw [show 4*e+7 = 1+(4*e+5+1) by omega]
  refine ⟨_,add.seq (ev.seq store),write_same ..,(write_other ne.symm _ _).trans two,?_⟩
  intro r a b c d f
  rw [write_other f,keep r a b d]
  exact write_other c _ _

theorem init_eval (sz : m 0 = n) (level : m 9 = k) (high : 256*2^n ≤ H)
    (bits : 3*n+2*payload n k+14 ≤ W) :
    ∃ t l, l ≤ 16*n+4*k+100 ∧ Eval H W initCode m t l ∧ Base n k t ∧ Pointers n t ∧
      (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j → t j = m j) := by
  have width : n+10 ≤ W := by omega
  have last := last_addr n high width
  have room := Pack.base_room n
  have reg : Addr H W 34 := last.down (by unfold work Scale.start; omega)
  have enough : k+2 ≤ payload n k := by
    calc
      k+2 ≤ stride k := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ (n+1)*stride k := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ payload n k := payload_ge n k
  obtain ⟨s,l,le,ev,ptr,z,o,three,keep⟩ := initPointers_eval sz high width
  let s₁ := write s 5 ((2*n : Nat) : Int)
  let s₂ := write s₁ 5 ((2*n+1 : Nat) : Int)
  have r₀ : Addr H W 0 := reg.down (by decide)
  have r₅ : Addr H W 5 := reg.down (by decide)
  have add := Eval.binary .add (m:=s) r₅ r₀ r₀ (nat_data (e:=2*n) (by omega))
    (by rw [Bin.apply,keep 0 (by omega),sz,Nat.two_mul,Int.natCast_add])
  have inc := Eval.binary .add (m:=s₁) r₅ r₅ (reg.down (j:=3) (by decide))
    (nat_data (e:=2*n+1) (by omega)) (by simp [Bin.apply,s₁,write,o])
  obtain ⟨u,first,base,two,save⟩ := storePower_eval (m:=s₂) (i:=5) (j:=2) (dst:=32)
    (e:=2*n+1) (by simp [s₂,s₁,write,z]) (by simp [s₂,s₁,write,o])
    (by simp [s₂,s₁,write,z]) reg (by decide) (by decide) (by decide) (by decide) (by omega)
  have before (j : Nat) (hj : j < 4 ∨ j = 9) : u j = s j := by
    rw [save j (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [s₂,s₁,write,show j ≠ 5 by omega]
  obtain ⟨t,second,spacing,two',same⟩ := storePower_eval (m:=u) (i:=9) (j:=4) (dst:=6)
    (e:=k+2) ((before 2 (by omega)).trans z) ((before 3 (by omega)).trans o)
    (by simp [before 9 (by omega),keep 9 (by omega),level,two])
    reg (by decide) (by decide) (by decide) (by decide) (by omega)
  have fixed (j : Nat) (hj : j < 4 ∨ j = 8 ∨ j = 9 ∨ j = 25 ∨ 38 ≤ j) : t j = s j := by
    rw [same j (by omega) (by omega) (by omega) (by omega) (by omega),
      save j (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [s₂,s₁,write,show j ≠ 5 by omega]
  have frame (j : Nat) (hj : j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j) : t j = m j :=
    (fixed j (by omega)).trans (keep j hj)
  refine ⟨_,_,by omega,ev.seq (add.seq (inc.seq (first.seq second))),
    ⟨(frame 0 (by omega)).trans sz,(fixed 2 (by omega)).trans z,(fixed 3 (by omega)).trans o,
      two',?_,?_,(fixed 25 (by omega)).trans three,?_⟩,
    ptr.frame (fun j hj _ => fixed j (by omega)),frame⟩
  · rw [same 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      save 5 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact write_same ..
  · simpa [stride] using spacing
  · exact (same 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base

end MSSC.RAM.Flow.Radix
