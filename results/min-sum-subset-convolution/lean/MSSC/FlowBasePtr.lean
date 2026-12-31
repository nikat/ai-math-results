import MSSC.FlowStart

/-!
Construct a pointer beyond both input tables using literal scratch
registers only. Starting from 128, double once per input dimension.
Register 3 remains zero for the back jump.
-/
namespace MSSC.RAM.Flow.Pack

def base (n : Nat) : Nat := 128*2^n

theorem base_room (n : Nat) : 64+6*2^n ≤ base n := by
  have := Nat.two_pow_pos n
  unfold base
  omega

theorem base_addr (n : Nat) : Addr (256*2^n) (n+10) (base n+62) := by
  have pos := Nat.two_pow_pos n
  have limit : base n+62 < 256*2^n := by unfold base; omega
  have width : (base n+62).log2 < n+8 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_add, Nat.mul_comm, show 2^8 = 256 from rfl]
    exact limit
  exact ⟨limit,by omega⟩

private theorem base_succ (n : Nat) : base (n+1) = base n + base n := by
  rw [base,base,Nat.pow_succ,Nat.mul_two,Nat.mul_add]

private def double : Cmd :=
  .seq (.op (.add 25 25 25)) (.op (.sub 7 7 5))

def pointer : Cmd :=
  .seq (.op (.literal 3 0))
    (.seq (.op (.literal 5 1))
    (.seq (.op (.add 7 0 3))
    (.seq (.op (.literal 25 128))
          (.loop 7 3 double))))

private structure PointerInv (m : Mem) (n r : Nat) (u : Mem) : Prop where
  bound : r ≤ n
  zero : u 3 = 0
  one : u 5 = 1
  count : u 7 = r
  ptr : u 25 = base (n-r)
  keep : ∀ i, i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 25 → u i = m i

variable {n H W : Nat} {m : Mem}

private theorem pointer_step (reg : Addr H W (base n)) {r : Nat} {u : Mem}
    (h : PointerInv m n (r+1) u) :
    0 < u 7 ∧ ∃ t, Eval H W double u t 2 ∧ t 3 ≤ 0 ∧ PointerInv m n r t := by
  have room := base_room n
  have size : n < 2^n := Nat.lt_two_pow_self
  have bound := h.bound
  have r₅ : Addr H W 5 := reg.down (by omega)
  have r₇ : Addr H W 7 := reg.down (by omega)
  have r₂₅ : Addr H W 25 := reg.down (by omega)
  have next : Addr H W (base (n-r)) :=
    reg.down (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by decide) (Nat.sub_le n r)))
  have count : Addr H W r := reg.down (by omega)
  let v := write u 25 (base (n-r))
  have add := Eval.binary .add (m:=u) r₂₅ r₂₅ r₂₅ next.data (by
    simp only [Bin.apply,h.ptr]
    rw [show n-r = n-(r+1)+1 by omega,base_succ,Int.natCast_add])
  have sub := Eval.binary .sub (m:=v) r₇ r₇ r₅ count.data (by
    simp [Bin.apply,v,write,h.count,h.one])
  refine ⟨by rw [h.count]; omega,_,add.seq sub,by simp [v,write,h.zero],?_⟩
  refine ⟨by omega,by simp [v,write,h.zero],by simp [v,write,h.one],
    by simp,by simp [v,write],?_⟩
  intro i a b c d
  rw [write_other c, show v i = u i from write_other d _ _, h.keep i a b c d]

theorem pointer_eval (sz : m 0 = n) (reg : Addr H W (base n)) :
    ∃ t, Eval H W pointer m t (4*n+5) ∧ t 3 = 0 ∧ t 5 = 1 ∧ t 25 = base n ∧
      (∀ i, i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 25 → t i = m i) := by
  have room := base_room n
  have size : n < 2^n := Nat.lt_two_pow_self
  have minBase : 128 ≤ base n := by unfold base; omega
  have r₀ : Addr H W 0 := reg.down (by omega)
  have r₃ : Addr H W 3 := reg.down (by omega)
  have r₅ : Addr H W 5 := reg.down (by omega)
  have r₇ : Addr H W 7 := reg.down (by omega)
  have r₂₅ : Addr H W 25 := reg.down (by omega)
  have count : Addr H W n := reg.down (by omega)
  let m₁ := write m 3 0
  let m₂ := write m₁ 5 1
  let m₃ := write m₂ 7 n
  let m₄ := write m₃ 25 128
  have e₁ : Eval H W (.op (.literal 3 0)) m m₁ 1 := .op (.literal r₃ r₀.data)
  have e₂ : Eval H W (.op (.literal 5 1)) m₁ m₂ 1 :=
    .op (.literal r₅ (reg.down (j:=1) (by omega)).data)
  have e₃ := Eval.binary .add (m:=m₂) r₇ r₀ r₃ count.data (by
    simp [Bin.apply,m₂,m₁,write,sz])
  have e₄ : Eval H W (.op (.literal 25 128)) m₃ m₄ 1 :=
    .op (.literal r₂₅ (reg.down minBase).data)
  have init : PointerInv m n n m₄ := by
    refine ⟨Nat.le_refl _,?_,?_,?_,?_,?_⟩
    · simp [m₄,m₃,m₂,m₁,write]
    · simp [m₄,m₃,m₂,write]
    · simp [m₄,m₃,write]
    · simp [m₄,base]
    · intro i a b c d
      simp [m₄,m₃,m₂,m₁,write,a,b,c,d]
  obtain ⟨t,ev,done⟩ := loop_fixed (PointerInv m n) 2 r₇ r₃
    (fun _ h => by rw [h.count]; decide) (fun _ _ h => pointer_step reg h) init
  refine ⟨t,?_,done.zero,done.one,done.ptr,done.keep⟩
  rw [show 4*n+5 = 1+(1+(1+(1+(n*(2+2)+1)))) by omega]
  exact e₁.seq (e₂.seq (e₃.seq (e₄.seq ev)))

end MSSC.RAM.Flow.Pack
