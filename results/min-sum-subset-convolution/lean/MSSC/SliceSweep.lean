import MSSC.SliceBody

/-! Complete all columns of one rectangular transform. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q s d L H W k w i r : Nat} {m t v : Mem}
  {M : Kron.Matrix p q} {f : Nat → Int}

def Written (d q L i : Nat) (f : Nat → Int) (m : Mem) :=
  ∀ b : Fin q, ∀ a, a < i → m (d+(b.val*L+a)) = f (b.val*L+a)

private theorem step_written (hi : i < L) (out : 64 ≤ d) (start : Written d q L i f m)
    (col : ∀ b : Fin q, t (d+(b.val*L+i)) = f (b.val*L+i))
    (same : ∀ j, j < 10 ∨ j = 12 ∨ 19 < j → (∀ b : Fin q, j ≠ d+(b.val*L+i)) → t j = m j) :
    Written d q L (i+1) f t := by
  intro b a ha
  by_cases eq : a = i
  · rw [eq]; exact col b
  refine (same _ (by omega) ?_).trans (start b a (by omega))
  intro c e
  have num := Nat.add_left_cancel e
  have rem := congrArg (· % L) num
  rw [Nat.mul_comm b.val,Nat.mul_comm c.val,Nat.mul_add_mod,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (by omega : a < L)] at rem
  exact eq rem

private theorem loop_eval (free : Room H W s d L p q)
    (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ j, j < p*L → (f j).natAbs ≤ 2^w) (bits : 2*k+w+2 ≤ W)
    (src : Tape s (p*L) f m) (cur : Cursor s d L p i r m) (len : i+r = L)
    (written : Written d q L i (Kron.rotateSlice M L f) m) :
    ∃ t, Eval H W (.loop 13 2 (body (rows M))) m t (r*(q*(6*p+3)+6)+1) ∧
      Written d q L L (Kron.rotateSlice M L f) t ∧ Unchanged d (q*L) m t := by
  have reg := free.last.down (j:=13) (by have := free.src; omega)
  induction r generalizing i m with
  | zero =>
    rw [Nat.zero_mul]
    rw [Nat.add_zero] at len
    exact ⟨m,.done reg (by rw [cur.left]; decide),len ▸ written,fun _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨u,run,next,col,same⟩ := body_eval free hp hc hv bits src cur len
    have fr : Unchanged d (q*L) m u := by
      intro j hj out
      exact same j hj (fun z => by have := column_lt z (show i < L by omega); omega)
    have filled := step_written (by omega) free.dst written col same
    obtain ⟨t,tail,done,save⟩ := ih (fr.source free src) next (by omega) filled
    rw [Nat.succ_mul,show r*(q*(6*p+3)+6)+(q*(6*p+3)+6)+1 =
      1+(q*(6*p+3)+4)+1+(r*(q*(6*p+3)+6)+1) by omega]
    exact ⟨t,.again reg (by rw [cur.left]; omega) run (reg.down (by decide))
      (Int.le_of_eq next.zero) tail,done,fr.trans save⟩

def sweepCost (p q L : Nat) := L*(q*(6*p+3)+6)+3

theorem sweep_eval (free : Room H W s d L p q)
    (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ j, j < p*L → (f j).natAbs ≤ 2^w) (bits : 2*k+w+2 ≤ W)
    (src : Tape s (p*L) f m) (zero : m 2 = 0) (one : m 3 = 1)
    (base : m 10 = s) (dst : m 11 = d) (size : m 12 = L) :
    ∃ t, Eval H W (sweep p (rows M)) m t (sweepCost p q L) ∧
      Tape d (q*L) (Kron.rotateSlice M L f) t ∧ Unchanged d (q*L) m t := by
  have reg := free.last.down (j:=19) (by have := free.src; omega)
  have far := free.far
  rw [Nat.succ_mul] at far
  let u := write m 19 p
  let v := write u 13 L
  have width : Data W (p : Int) :=
    Nat.le_trans (Kron.width_of_pow (v:=(p : Int)) hp) (by omega)
  have lit : Eval H W (.op (.literal 19 p)) m u 1 := .op (.literal reg width)
  have copy := Eval.binary .add (m:=u) (reg.down (j:=13) (by decide))
    (reg.down (j:=12) (by decide)) (reg.down (j:=2) (by decide))
    (far.down (j:=L) (by omega)).data (by simp [Bin.apply,u,write,size,zero])
  have fr : Unchanged d (q*L) m v := fun j hj _ =>
    (write_other (i:=13) (by omega) _ _).trans (write_other (i:=19) (by omega) _ _)
  have cur : Cursor s d L p 0 L v := by
    constructor <;> simp [u,v,write,base,dst,size,zero,one]
  obtain ⟨t,loop,filled,same⟩ := loop_eval free hp hc hv bits (fr.source free src) cur
    (Nat.zero_add _) (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))
  rw [sweepCost,show L*(q*(6*p+3)+6)+3 = 1+(1+(L*(q*(6*p+3)+6)+1)) by omega]
  refine ⟨t,lit.seq (copy.seq loop),?_,fr.trans same⟩
  intro j hj
  have pos : 0 < L := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
  let b : Fin q := ⟨j/L,(Nat.div_lt_iff_lt_mul pos).mpr hj⟩
  have eq : b.val*L+j%L = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
  have result := filled b (j%L) (Nat.mod_lt _ pos)
  rwa [eq] at result

end MSSC.RAM.Flow.SliceK
