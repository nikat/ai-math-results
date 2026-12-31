import MSSC.PackSortBuffer

/-! Constant polynomial overhead for an indexed copy and the
corresponding counter update. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {b j c x r a : I → Nat}

theorem deposit (addr : Reads S a) (key : Reads S x) (counter : Fixed S c)
    (next : Reads S r) (ok : ∀ i, a i < S.h i) (cap : ∀ i, c i < S.h i) :
    Write S (fun i => write (write (S.data i) (a i) (↑(x i))) (c i) (↑(r i)))
      (fun _ => 0) := by
  let v := fun i => (↑(r i) : Int)
  let m := fun i => write (S.data i) (a i) (↑(x i))
  have ready : Read ((S.bind v).update m) v := ((freeze next).update m).get
  exact borrow next (((addr.store ok key).bind v).comp
    (((counter.bind v).update m).get.store cap ready))

theorem read_key {xs : I → List Nat} {width : I → Nat}
    (addr : Reads S b) (idx : Reads S j) (cap : Poly S.n width)
    (ok : ∀ i, b i + (xs i).length ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (b i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (lt : ∀ i, j i < (xs i).length) :
    Reads S (fun i => (xs i)[j i]'(lt i)) := by
  apply load_nat (addr.add idx) (fun i => by have := ok i; have := lt i; omega)
    (fun i => live i _ (lt i))
  apply short_of_power cap
  intro i
  exact Nat.le_of_lt (bound i _ (List.getElem_mem (lt i)))

theorem place {xs ws : I → List Nat} {bit width : I → Nat} (side : Nat)
    (base : Fixed S b) (size : Fixed S (fun i => (xs i).length))
    (idx : Reads S j) (digit : Reads S bit) (num : Poly S.n bit)
    (cap : Poly S.n width) (room : ∀ i, b i + 2*(xs i).length+1 ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (b i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (lt : ∀ i, j i < (xs i).length)
    (prev : ∀ i, S.data i (b i+2*(xs i).length) = ↑(ws i).length)
    (space : ∀ i, (ws i).length ≤ (xs i).length) :
    Write S (fun i =>
      let v := (xs i)[j i]'(lt i)
      let hit := v / 2^bit i % 2 = side
      write (write (S.data i)
        (if hit then b i+(xs i).length+(ws i).length else b i+j i) (↑v))
        (b i+2*(xs i).length) (↑(if hit then (ws i).length+1 else (ws i).length : Nat)))
      (fun _ => 0) := by
  have ok (i : I) : b i+2*(xs i).length < S.h i := room i
  have cp : Fixed S (fun i => b i+2*(xs i).length) :=
    fun _ p m => (base p m).add ((Reads.const _ 2).mul (size p m))
  have keys := read_key base.get idx cap (fun i => by have := ok i; omega) live bound lt
  have sm : Poly S.n (fun i => word (↑(xs i).length)) := size.get.short
  have acc := load_nat cp.get ok prev (sm.le fun i => Data.smaller (Nat.le_refl _) (space i))
  have bitval := keys.bit digit num
  apply deposit (bitval.ite_eq (.const _ side)
      ((base.get.add size.get).add acc) (base.get.add idx)) keys cp
    (bitval.ite_eq (.const _ side) (acc.add (.const _ 1)) acc) _ ok
  intro i
  have := lt i
  have := space i
  have := ok i
  split <;> omega

end MSSC.Edition2.Sort
