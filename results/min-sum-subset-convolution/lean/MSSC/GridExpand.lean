import MSSC.GridImage

/-! The offset construction is insensitive to collisions. Two pairs
with the same offsets read the same word, and both occur in the stream. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

variable {α β : Type} (as : List α) (bs : List β)
    (X : α → Nat × Nat) (Y : β → Nat × Nat) (A : α → β → Point p n)

def decode (m : Mem) (defaultWord : Word p n) (e f : Nat × Nat) : Point p n :=
  (if h : e.1+f.1 < p^n then unindex ⟨e.1+f.1,h⟩ else defaultWord,m (e.2+f.2),1)

def expand (a b z : Nat) (m : Mem) (defaultWord : Word p n) : Grid p n :=
  ⟨a,b,z,as.map X,bs.map Y,decode m defaultWord⟩

structure Exact (m : Mem) (W y : Nat) : Prop where
  row : ∀ i ∈ as, ∀ j ∈ bs, (index (A i j).1).val = (X i).1+(Y j).1
  value : ∀ i ∈ as, ∀ j ∈ bs, m ((X i).2+(Y j).2) = (A i j).2.1
  weight : ∀ i ∈ as, ∀ j ∈ bs, (A i j).2.2 = 1
  bounds : ∀ i ∈ as, ∀ j ∈ bs, 80 ≤ (X i).2+(Y j).2 ∧ (X i).2+(Y j).2 < y
  data : ∀ i ∈ as, ∀ j ∈ bs, Data W ((index (A i j).1).val : Int) ∧ Data W (A i j).2.1

variable (fallback : Word p n)

theorem Exact.read (rd : Exact as bs X Y A m W y) {i : α} {j : β} (hi : i ∈ as) (hj : j ∈ bs) :
    decode m fallback (X i) (Y j) = A i j := by
  rw [decode,← rd.row i hi j hj,rd.value i hi j hj]
  rw [dite_eq_left (index (A i j).1).isLt,unindex_index,← rd.weight i hi j hj]

theorem Exact.items (rd : Exact as bs X Y A m W y) :
    (expand as bs X Y a b z m fallback).items = as.flatMap fun i => bs.map (A i) := by
  simp only [expand,Grid.items,points,List.flatMap_map,List.map_map]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  exact fun j hj => rd.read as bs X Y A fallback hi hj

theorem Exact.image (rd : Exact as bs X Y A m W y)
    (la : 80 ≤ a) (lb : 80 ≤ b)
    (sa : a+2*as.length ≤ y) (sb : b+2*bs.length ≤ y)
    (out : y ≤ z) (far : Addr H W (z+3*(as.length*bs.length)))
    (left : QuotaK.Tape m a (pairs (as.map X))) (right : QuotaK.Tape m b (pairs (bs.map Y)))
    (fit : ∀ i ∈ as, Data W ((X i).1 : Int) ∧ Data W ((X i).2 : Int))
    (sound : Sound L w (as.flatMap fun i => bs.map (A i))) :
    Image H W L w y m (expand as bs X Y a b z m fallback) := by
  refine ⟨la,lb,?_,?_,out,?_,left,right,?_,?_,?_⟩
  · simpa only [expand,List.length_map] using sa
  · simpa only [expand,List.length_map] using sb
  · simpa only [Grid.stop,expand,List.length_map] using far
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact fit i hi
  · intro e he f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    have eq := rd.row i hi j hj
    have bound := rd.bounds i hi j hj
    have data := rd.data i hi j hj
    rw [eq] at data
    refine ⟨?_,?_,?_,bound.1,bound.2,data.1,?_⟩
    all_goals simp only [expand,rd.read as bs X Y A fallback hi hj]
    · exact eq
    · exact rd.value i hi j hj
    · exact rd.weight i hi j hj
    · exact data.2
  · rwa [rd.items as bs X Y A fallback]

end MSSC.RAM.Flow.GridK
