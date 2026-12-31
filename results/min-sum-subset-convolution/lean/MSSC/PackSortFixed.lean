import MSSC.PackSortMath
import MSSC.PackConsume
import MSSC.PackFiniteRead

/-! The address and the length are held in private registers.
Neither changes as the two arrays and the counter are overwritten. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {v k : I → Nat}

def Fixed (S : Scope I) (v : I → Nat) : Prop :=
  ∀ ⦃J : Type⦄ (p : J → I) (m : J → Mem),
    Reads ((S.pre p).update m) (fun j => v (p j))

theorem Fixed.get (f : Fixed S v) : Reads S v := f id S.data

theorem Fixed.update (f : Fixed S v) (m : I → Mem) : Fixed (S.update m) v :=
  fun _ p a => f p a

theorem Fixed.bind (f : Fixed S v) (w : I → Int) : Fixed (S.bind w) v :=
  fun _ p m => (f p m).bind (fun i => w (p i))

theorem Fixed.within (f : Fixed S v) (k : I → Nat) (d : I → Nat → Mem) :
    Fixed (S.within k d) (fun i => v i.1) :=
  fun _ p m => (f (fun j => (p j).1) m).bind (fun j => ↑(p j).2.val)

theorem freeze (vread : Reads S v) : Fixed (S.bind (fun i => ↑(v i))) v := by
  intro J p m
  exact Read.bound_arg ((S.pre p).update m) (vread.short.pre p)

theorem fixed_index (count : Reads S k) (d : I → Nat → Mem) :
    Fixed (S.within k d) (fun i => i.2.val) := by
  intro J p m
  have h : Poly S.n (fun i => word (k i)) := count.short
  exact Read.bound_arg (((S.pre Sigma.fst).pre p).update m)
    ((h.pre (fun j => (p j).1)).le fun j =>
      Data.smaller (Nat.le_refl _) (Nat.le_of_lt (p j).2.isLt))

theorem load_nat {u : I → Nat} (addr : Reads S k) (ok : ∀ i, k i < S.h i)
    (val : ∀ i, S.data i (k i) = ↑(u i))
    (small : Short S.n (fun i => ↑(u i))) : Reads S u := by
  have size : Short S.n (fun i => S.data i (k i)) := by
    simpa only [val] using small
  exact (addr.load ok size).congr val

theorem borrow {d : I → Mem} {t : I → Nat} (x : Reads S v)
    (go : Write (S.bind (fun i => ↑(v i))) d t) : Write S d t :=
  ((Read.scan x).continueWith go).mono fun _ => by simp

end MSSC.Edition2.Sort
