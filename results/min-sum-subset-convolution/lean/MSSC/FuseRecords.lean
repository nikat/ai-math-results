import MSSC.FuseCoeff

/-! Every sparse record has a tensor word and a binary suffix. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s r b n Q u k w A B M L E H W x a c j h β : Nat}
variable {F : Factor p q s r} {T : Tensor3 p q s}

abbrev Item (p b n : Nat) := Word p n × Word (2^b) n × Int × Int

def encode (e : Item p b n) : Point (p*2^b) n :=
  (paired e.1 e.2.1,e.2.2)

def Layer (xs : List (Item p b n)) (A : Nat) :=
  ∀ x ∈ xs, suffixWeight x.2.1 = A

def filtered (Q : Nat) (T : Tensor3 p q s) (xs : List (Item p b n))
    (ys : List (Item q b n)) (z : Word s n) (o : Word (2^b) n) (target : Int) : Int :=
  (xs.map fun x => (ys.map fun y =>
    if ExactFilter.hit Q (x.2.2.1+y.2.2.1-target) ∧ suffixDisjoint x.2.1 y.2.1 o then
      x.2.2.2*y.2.2.2*Tensor.product n (fun i => T (x.1 i) (y.1 i) (z i))
    else 0).sum).sum

variable {xs : List (Item p b n)} {ys : List (Item q b n)}

theorem record_eq (Q : Nat) (T : Tensor3 p q s) (hx : Layer xs A) (hy : Layer ys B)
    (z : Word s n) (o : Word (2^b) n) (ho : suffixWeight o = A+B) (target : Int) :
    recordSum Q (tensorPair T (unionBlock b)) (xs.map encode) (ys.map encode)
        (paired z o) target = filtered Q T xs ys z o target := by
  unfold recordSum filtered
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x h₁
  simp only [Function.comp_apply,List.map_map,encode]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y h₂
  simp only [Function.comp_apply,encode]
  rw [coefficient T x.1 y.1 z x.2.1 y.2.1 o (by rw [hx _ h₁,hy _ h₂,ho])]
  by_cases ok : suffixDisjoint x.2.1 y.2.1 o <;> simp [ok]

def combined (b : Nat) (F : Factor p q s r) := F.pair (unionBlockFactor b)

theorem combined_exact (b : Nat) (ok : F.Exact T) :
    (combined b F).Exact (tensorPair T (unionBlock b)) := ok.pair (unionBlock_exact b)

theorem query_eq {m : Mem} (pos : 0 < Q) (hx : Layer xs A) (hy : Layer ys B)
    (out : Output Q x (tensorPair T (unionBlock b)) (xs.map encode) (ys.map encode) pos m)
    (z : Word s n) (o : Word (2^b) n) (ho : suffixWeight o = A+B) (target : Int) :
    m (x+((index (paired z o)).val*Q+(Cyclic.key pos target).val)) =
      filtered Q T xs ys z o target :=
  (out (paired z o) target).trans (record_eq Q T hx hy z o ho target)

end MSSC.RAM.Flow.FuseK
