import MSSC.RingHistogram
import MSSC.FlowPass
import MSSC.KronIndex

/-! Flatten signed weighted records into a single scatter stream.
An address encodes the modular key followed by the word index. -/
namespace MSSC.RAM.Flow.HistK
open Kron

abbrev Point (p n : Nat) := Word p n × Int × Int

variable {p q s n Q L w : Nat} {xs : List (Point p n)}

def entries (pos : 0 < Q) (y : Nat) (xs : List (Point p n)) : List Scatter.Entry :=
  xs.map fun e => (y+(Cyclic.key pos e.2.1).val*p^n+(index e.1).val,e.2.2)

def bucket (xs : List (Point p n)) (a : Word p n) : List (Int × Int) :=
  (xs.filter (fun e => decide (index a = index e.1))).map Prod.snd

private theorem bucket_cons (x : Point p n) (xs : List (Point p n)) (a : Word p n) :
    bucket (x::xs) a =
      if index a = index x.1 then x.2 :: bucket xs a else bucket xs a := by
  simp only [bucket,List.filter_cons,decide_eq_true_eq]
  split <;> rfl

private theorem address_eq (a b : Word p n) (i j : Fin Q) (y : Nat) :
    y+(i.val*p^n+(index a).val) = y+j.val*p^n+(index b).val ↔
      i = j ∧ index a = index b := by
  rw [Nat.add_assoc y (j.val*p^n),Nat.add_left_cancel_iff]
  constructor
  · intro h
    rw [Nat.mul_comm i.val,Nat.mul_comm j.val] at h
    have key := congrArg (fun t => t % p^n) h
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (index a).isLt,
      Nat.mod_eq_of_lt (index b).isLt] at key
    rw [key] at h
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (index a).isLt
    exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel h)),Fin.ext key⟩
  · rintro ⟨rfl,h⟩
    rw [h]

theorem increments_eq (pos : 0 < Q) (y : Nat) (xs : List (Point p n))
    (a : Word p n) (j : Fin Q) :
    Scatter.increments (y+(j.val*p^n+(index a).val)) (entries pos y xs) =
      Cyclic.histogram pos (bucket xs a) j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [entries,List.map_cons,Scatter.increments,←entries,ih,bucket_cons]
    by_cases h : index a = index x.1
    · simp only [address_eq,h,and_true,ite_true,Cyclic.histogram,List.map_cons,List.sum_cons]
    · simp only [address_eq,h,and_false,ite_false,Int.zero_add]

theorem bucket_length (length : xs.length ≤ 2^L) (a : Word p n) :
    (bucket xs a).length ≤ 2^L := by
  rw [bucket,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) length

theorem bucket_weights (weights : ∀ e ∈ xs, e.2.2.natAbs ≤ 2^w) (a : Word p n) :
    ∀ x ∈ bucket xs a, x.2.natAbs ≤ 2^w := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact weights e (List.mem_filter.mp he).1

private theorem sum_bucket (xs : List (Point p n))
    (F : Word p n → List (Int × Int) → Int) (g : Word p n → (Int × Int) → Int)
    (nil : ∀ a, F a [] = 0) (cons : ∀ a x l, F a (x::l) = g a x + F a l) :
    sum p n (fun a => F a (bucket xs a)) = (xs.map (fun e => g e.1 e.2)).sum := by
  induction xs with
  | nil => exact sum_eq_zero _ nil
  | cons x xs ih =>
    let term (a : Word p n) := if index a = index x.1 then g a x.2 else 0
    have get (a : Word p n) : F a (bucket (x::xs) a) = term a + F a (bucket xs a) := by
      rw [bucket_cons]
      unfold term
      split
      · exact cons ..
      · rw [Int.zero_add]
    have off (a : Word p n) (ne : a ≠ x.1) : term a = 0 := by
      apply ite_eq_right
      intro h
      exact ne (by simpa only [unindex_index] using congrArg unindex h)
    rw [funext get,sum_add,sum_single _ _ off,ih,List.map_cons,List.sum_cons]
    simp [term]

/-- A pair contributes its signed product once at each compatible
output, including when several records share a word and residue. -/
def recordSum (Q : Nat) (T : Tensor3 p q s) (xs : List (Point p n))
    (ys : List (Point q n)) (z : Word s n) (target : Int) : Int :=
  (xs.map fun x => (ys.map fun y =>
    if ExactFilter.hit Q (x.2.1+y.2.1-target) then
      x.2.2*y.2.2*Tensor.product n (fun i => T (x.1 i) (y.1 i) (z i))
    else 0).sum).sum

theorem matched_sum (Q : Nat) (T : Tensor3 p q s) (xs : List (Point p n))
    (ys : List (Point q n)) (z : Word s n) (target : Int) :
    sum p n (fun a => sum q n (fun b =>
      Cyclic.matched Q (bucket xs a) (bucket ys b) target *
        Tensor.product n (fun i => T (a i) (b i) (z i)))) =
      recordSum Q T xs ys z target := by
  let coeff (a : Word p n) (b : Word q n) :=
    Tensor.product n (fun i => T (a i) (b i) (z i))
  let pair (x y : Int × Int) :=
    if ExactFilter.hit Q (x.1+y.1-target) then x.2*y.2 else 0
  let G (a : Word p n) (x : Int × Int) :=
    sum q n (fun b => ((bucket ys b).map (pair x)).sum * coeff a b)
  let F (a : Word p n) (l : List (Int × Int)) :=
    sum q n (fun b => Cyclic.matched Q l (bucket ys b) target * coeff a b)
  have nil (a : Word p n) : F a [] = 0 :=
    sum_eq_zero _ (fun b => Int.zero_mul (coeff a b))
  have cons (a : Word p n) (x : Int × Int) (l : List (Int × Int)) :
      F a (x::l) = G a x + F a l := by
    simp only [F,Cyclic.matched,List.map_cons,List.sum_cons,Int.add_mul,sum_add]
    rfl
  refine Eq.trans (sum_bucket xs F G nil cons) ?_
  unfold recordSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  refine sum_bucket ys (fun b l => (l.map (pair x.2)).sum * coeff x.1 b)
    (fun b y => if ExactFilter.hit Q (x.2.1+y.1-target) then
      x.2.2*y.2*coeff x.1 b else 0) (fun b => Int.zero_mul _) ?_
  intro b y l
  simp only [List.map_cons,List.sum_cons,Int.add_mul,pair]
  split <;> simp

end MSSC.RAM.Flow.HistK
