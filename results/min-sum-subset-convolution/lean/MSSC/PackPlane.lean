import MSSC.PackArray

/-! A bank consists of 2^n consecutive cells after the scaled arrays.
Bank contents may depend on the actual input and on the refinement
level. An arbitrary finite number of banks can be prepared successively. -/
namespace MSSC.Edition2
open RAM RAM.Flow Covering
variable {I : Type} {S : Scope I} {g : Nat} {q : I → Tape g}

theorem Live.updated (h : Live S q) {d : I → Mem}
    (same : ∀ x j, (q x).off+j < 132*2^(q x).n → d x j = S.data x j) :
    Live (S.update d) q := by
  refine ⟨h.size,h.dimReg,h.bitReg,h.offReg,h.room,?_,?_,?_⟩
  · intro x i
    apply Eq.trans (same _ _ _) (h.rows x i)
    have := i.isLt
    have := (q x).small
    have := Nat.two_pow_pos (q x).n
    unfold recordAddr
    omega
  · intro x i
    apply Eq.trans (same _ _ _) (h.left x i)
    have := i.isLt
    have := (q x).small
    unfold Scale.start Pack.base
    omega
  · intro x i
    apply Eq.trans (same _ _ _) (h.right x i)
    have := i.isLt
    have := (q x).small
    unfold Scale.start Pack.base
    omega

def Tape.base (z : Nat) (t : Tape g) := (132+z)*2^t.n-t.off

theorem Tape.end_base (z : Nat) (t : Tape g) : t.off+t.base z = (132+z)*2^t.n := by
  have := t.small
  have low : 2^t.n ≤ (132+z)*2^t.n := Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.add_sub_of_le (by omega)

theorem Tape.high (z : Nat) (t : Tape g) : 132*2^t.n ≤ t.off+t.base z := by
  rw [end_base]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem Live.base (h : Live S q) (z : Nat) : Reads S (fun x => (q x).base z) :=
  ((Reads.const S (132+z)).mul h.count).sub h.off

abbrev Plane (g : Nat) := (t : Tape g) → Table t.n

def ReadPlane (F : Plane g) : Prop :=
  ∀ {I : Type} {S : Scope I} {q : I → Tape g}, Live S q →
    ∀ i : (x : I) → Index (q x).n, Reads S (fun x => (i x).val) →
      Read S (fun x => F (q x) (i x))

def extendPlane (F : Plane g) (t : Tape g) (j : Nat) :=
  if h : j < 2^t.n then F t ⟨j,h⟩ else 0

def putPlane (S : Scope I) (q : I → Tape g) (z : Nat) (F : Plane g) (x : I) :=
  region (S.data x) ((q x).base z) (2^(q x).n) (extendPlane F (q x))

theorem putPlane_get (z : Nat) (F : Plane g) (x : I) (i : Index (q x).n) :
    putPlane S q z F x ((q x).base z+i.val) = F (q x) i := by
  unfold putPlane
  rw [region_at _ _ _ i.isLt]
  simp [extendPlane,i.isLt]

theorem Live.put (h : Live S q) (z : Nat) (F : Plane g) :
    Live (S.update (putPlane S q z F)) q := by
  apply h.updated
  intro x j lt
  have := (q x).high z
  exact ite_eq_right (by omega)

theorem Live.prepare (h : Live S q) (z : Nat) {F : Plane g} (ready : ReadPlane F)
    (room : ∀ x, (133+z)*2^(q x).n ≤ (q x).off+S.h x) :
    Write S (putPlane S q z F) (fun x => 2^(q x).n) := by
  let b := fun x => (q x).base z
  let n := fun x => 2^(q x).n
  let f := fun x => extendPlane F (q x)
  have inside (x : I) : b x+n x ≤ S.h x := by
    have eq := (q x).end_base z
    have hc := room x
    rw [show 133+z = 132+z+1 by omega,Nat.succ_mul] at hc
    unfold b n
    omega
  have inputs := h.fillScope (base:=b) n f (fun x => (q x).high z)
  apply Write.fill (base:=b) (f:=f) h.count (inputs.base z) _ inside
  have idx := Read.at_index h.count (block S b f)
  exact (ready inputs (fun i => i.2) idx).congr fun i =>
    by
      unfold f extendPlane
      rw [dite_eq_left i.2.isLt]

end MSSC.Edition2
