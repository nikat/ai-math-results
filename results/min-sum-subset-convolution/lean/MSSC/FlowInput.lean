import MSSC.FlowCopy
import MSSC.FlowCopySetup
import MSSC.FlowCopyBounds

/-!
Put the two input tables in adjacent, disjoint arrays beyond the
working registers and count tape. The prefix is already in place
after the prologue. The second pass copies any remaining entries.
-/
namespace MSSC.RAM.Flow.Copy
open Pack
variable {n β H W : Nat} {m t : Mem} {f g : Table n}

def inputs := Cmd.seq prologue (.seq setup code)

structure Arrays (β : Nat) (f g : Table n) (m : Mem) : Prop where
  size : m 0 = n
  bits : m 1 = β
  left : ∀ i : Index n, m (base n + i.val) = f i
  right : ∀ i : Index n, m (base n + 2^n + i.val) = g i

def Protected (n i : Nat) := i < 2 ∨ base n ≤ i ∧ i < base n + 2*2^n

theorem Arrays.frame (h : Arrays β f g m)
    (eq : ∀ i, Protected n i → t i = m i) : Arrays β f g t := by
  refine ⟨(eq 0 (Or.inl (by decide))).trans h.size,
    (eq 1 (Or.inl (by decide))).trans h.bits,?_,?_⟩
  · intro i
    exact (eq _ (Or.inr (by have := i.isLt; omega))).trans (h.left i)
  · intro i
    exact (eq _ (Or.inr (by have := i.isLt; omega))).trans (h.right i)

theorem Arrays.write_free (h : Arrays β f g m) {i : Nat}
    (free : ¬Protected n i) (x : Int) : Arrays β f g (write m i x) :=
  h.frame (fun j hj => write_other (i:=i) (j:=j) (fun e => free (e ▸ hj)) m x)

def inputBound (n β : Nat) := 8*n+682*β+2971+14*2^n

theorem inputs_eval (hf : Bounded β f) (hg : Bounded β g)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ t k, k ≤ inputBound n β ∧ Eval H W inputs (initial n β f g).mem t k ∧ Arrays β f g t := by
  obtain ⟨u,k,hk,first,lay⟩ := prologue_eval hf hg high bits
  have n₀ : u 0 = n := (lay.header 0 (by decide)).trans rfl
  have last := last_addr n high (W:=W) (by omega)
  obtain ⟨s,l,hl,init,z,o,L,src,dst,_,rest⟩ := setup_eval n₀ (last.down (by omega))
  have ls := lay.frame rest
  have bound := source hf hg ls (W:=W) (by omega)
  obtain ⟨t,move,copy,same⟩ :=
    copy_eval z o L src dst (Nat.le_refl _) (separate n) last bound
  have all := combined ls copy same
  refine ⟨t,k+(l+(7*remaining n + 1)),?_,first.seq (init.seq move),?_,?_,?_,?_⟩
  · rw [prologueBound_eq] at hk
    unfold inputBound remaining
    omega
  · rw [same 0 (Or.inl (by decide)) (Or.inl (by omega)),ls.header _ (by decide)]
    rfl
  · rw [same 1 (Or.inl (by decide)) (Or.inl (by omega)),ls.header _ (by decide)]
    rfl
  · intro i
    rw [all i.val (by have := i.isLt; omega),initial_left]
  · intro i
    rw [Nat.add_assoc,all (2^n+i.val) (by have := i.isLt; omega),← Nat.add_assoc,initial_right]

theorem inputs_run (hf : Bounded β f) (hg : Bounded β g) {p : Program}
    (frag : Contains p 0 (inputs.emit 0)) :
    ∃ k, k ≤ inputBound n β ∧
      let t := run p (initial n β f g) k
      t.halted = false ∧ t.pc = inputs.size ∧ Arrays β f g t.mem ∧
      t.width ≤ n+4*β+14 ∧ t.high ≤ 256*2^n ∧
      t.elapsed ≤ inputBound n β*(n+4*β+14)^2 ∧ space t ≤ 256*2^n*(n+4*β+14) := by
  obtain ⟨t,k,cap,h,ans⟩ := inputs_eval hf hg (Nat.le_refl _) (Nat.le_refl _)
  have pos := Nat.two_pow_pos n
  have ini := initial_at n β f g (H:=256*2^n) (W:=n+4*β+14)
    (by clear frag; omega) (by clear frag; omega)
  obtain ⟨fin,time,mem⟩ := h.cost frag ini
  refine ⟨k,cap,fin.live,?_,?_,fin.width,fin.high,?_,mem⟩
  · rw [fin.pcEq,Nat.zero_add]
  · rw [fin.memEq]; exact ans
  · change _ ≤ 0+k*(n+4*β+14)^2 at time
    rw [Nat.zero_add] at time
    exact Nat.le_trans time (Nat.mul_le_mul_right _ cap)

end MSSC.RAM.Flow.Copy
