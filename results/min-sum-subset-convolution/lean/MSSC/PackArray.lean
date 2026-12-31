import MSSC.PackRole

/-! Build a block of memory in increasing index order. The semantics
specifies the final value of every cell, including cells never visited.
Only the varying index and initial memory are supplied to the loop. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {base k : I → Nat}

def region (m : Mem) (base k : Nat) (f : Nat → Int) : Mem :=
  fun j => if base ≤ j ∧ j < base+k then f (j-base) else m j

theorem region_at (m : Mem) (base : Nat) (f : Nat → Int) {i k : Nat} (lt : i < k) :
    region m base k f (base+i) = f i := by
  simp [region,lt]

theorem region_step (m : Mem) (base k : Nat) (f : Nat → Int) :
    write (region m base k f) (base+k) (f k) = region m base (k+1) f := by
  funext i
  unfold write region
  by_cases eq : i = base+k
  · simp [eq]
  · rw [ite_eq_right eq]
    congr 1
    exact propext (by omega)

def block (S : Scope I) (base : I → Nat) (f : I → Nat → Int) (x : I) (i : Nat) :=
  region (S.data x) (base x) i (f x)

def fillScope (S : Scope I) (base k : I → Nat) (f : I → Nat → Int) :=
  S.within k (block S base f)

theorem Write.fill {f : I → Nat → Int}
    (count : Reads S k)
    (addr : Reads (fillScope S base k f) (fun a => base a.1))
    (value : Read (fillScope S base k f) (fun a => f a.1 a.2.val))
    (room : ∀ x, base x+k x ≤ S.h x) :
    Write S (fun x => block S base f x (k x)) k := by
  have start (x : I) : block S base f x 0 = S.data x := by
    funext j
    simp [block,region,show ¬ (base x ≤ j ∧ j < base x) by omega]
  have idx := Read.at_index count (block S base f)
  have inRange (a : Cursor k) : base a.1+a.2.val < S.h a.1 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.2.isLt (base a.1)) (room a.1)
  have one := (addr.add idx).store inRange value
  have step : Write (fillScope S base k f)
      (fun a => block S base f a.1 (a.2.val+1)) (fun _ => 0) :=
    one.congr fun _ => region_step ..
  exact (Write.repeatFixed (T:=fun _ => 0) count start step).mono fun _ => by simp

variable {g : Nat} {q : I → Tape g}
theorem Live.within (h : Live S q) (k : I → Nat) {d : I → Nat → Mem}
    (same : ∀ x u j, (q x).off+j < 132*2^(q x).n → d x u j = S.data x j) :
    Live (S.within k d) (fun a => q a.1) := by
  have original := h.pre (Sigma.fst (β:=fun x => Fin (k x)))
  apply Live.bind
  refine ⟨original.size,original.dimReg,original.bitReg,original.offReg,original.room,?_,?_,?_⟩
  · intro a i
    apply Eq.trans (same _ _ _ _) (h.rows a.1 i)
    have := i.isLt
    have := (q a.1).small
    have := Nat.two_pow_pos (q a.1).n
    unfold recordAddr
    omega
  · intro a i
    apply Eq.trans (same _ _ _ _) (h.left a.1 i)
    have := i.isLt
    have := (q a.1).small
    unfold Scale.start Pack.base
    omega
  · intro a i
    apply Eq.trans (same _ _ _ _) (h.right a.1 i)
    have := i.isLt
    have := (q a.1).small
    unfold Scale.start Pack.base
    omega

theorem Live.fillScope (h : Live S q) (k : I → Nat) (f : I → Nat → Int)
    (high : ∀ x, 132*2^(q x).n ≤ (q x).off+base x) :
    Live (fillScope S base k f) (fun a => q a.1) := by
  apply h.within
  intro x u j lt
  have := high x
  exact ite_eq_right (by omega)

end MSSC.Edition2
