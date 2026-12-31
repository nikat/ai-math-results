import MSSC.PackView

/-! Finite integer sums. The accumulated width grows by a bound on
the binary length of the loop limit, even when the loop itself has
exponentially many iterations. -/
namespace MSSC.Edition2
open RAM RAM.Flow

def tally (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => tally f i + f i

theorem tally_bound (f : Nat → Int) (i B : Nat)
    (cap : ∀ j, j < i → (f j).natAbs ≤ B) : (tally f i).natAbs ≤ i*B := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    rw [tally,Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le ..)
      (Nat.add_le_add (ih (fun j hj => cap j (by omega))) (cap i (by omega)))

theorem tally_add (f : Nat → Int) (u v : Nat) :
    tally f (u+v) = tally f u + tally (fun i => f (u+i)) v := by
  induction v with
  | zero => simp [tally]
  | succ v ih => rw [Nat.add_succ,tally,ih,Int.add_assoc]; rfl

variable {I : Type} {S : Scope I} {k T : I → Nat} {f : I → Nat → Int}

theorem Scan.tally (count : Reads S k)
    (body : Scan (S.pick k) (fun a => f a.1 a.2.val) (fun a => T a.1)) :
    Scan S (fun x => Edition2.tally (f x) (k x)) (fun x => (T x+1)*k x) := by
  let d := fun x => Edition2.tally (f x)
  apply Scan.fold (d:=d) count (Read.literal _ 0)
  have small : Short (fun a : Cursor k => S.n a.1) (fun a => d a.1 a.2.val) := by
    obtain ⟨q,bound⟩ := body.short
    have logs : Poly S.n (fun x => word (k x)) := count.short
    have power : Poly S.n (fun x => (S.n x+2)^q) := ⟨q,fun _ => Nat.le_refl _⟩
    apply short_of_power ((logs.add power).pre (fun a : Cursor k => a.1))
    intro i
    dsimp only [d]
    rw [Nat.pow_add]
    have fit : Data (word (k i.1)) (k i.1) := Nat.le_refl _
    have le : i.2.val ≤ 2^word (k i.1) :=
      Nat.le_trans (Nat.le_of_lt i.2.isLt) (size_of_data fit)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ le)
    apply tally_bound
    intro j hj
    exact size_of_data (bound ⟨i.1,⟨j,Nat.lt_trans hj i.2.isLt⟩⟩)
  have acc := Read.acc (S:=S) (d:=d) small
  exact ((body.bind _).add acc).congr fun i => Int.add_comm _ _

theorem Read.tally (count : Reads S k)
    (body : Read (S.pick k) (fun a => f a.1 a.2.val)) :
    Scan S (fun x => Edition2.tally (f x) (k x)) k :=
  (Scan.tally (T:=fun _ => 0) (f:=f) count body.scan).mono fun _ => by simp

end MSSC.Edition2
