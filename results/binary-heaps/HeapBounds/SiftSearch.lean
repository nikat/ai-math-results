import HeapBounds.Merge

/-! A sift can first expose the path of winning children, and then insert the
new root by binary search among all stopping points on that path. -/
namespace HeapBounds.Sift
open Prog Tree

/-- The comparison at index i asks whether the insertion stops at or
above i. Entry len is also available as a final stopping point. -/
structure Plan where
  len : Nat
  key : Nat → Nat
  place : Nat → Tree

def Plan.new (p : Plan) (y : Nat) (stop : Tree) (put : Tree → Tree) : Plan where
  len := p.len + 1
  key := fun i => Nat.casesOn i y p.key
  place := fun i => Nat.casesOn i stop fun j => put (p.place j)

structure Plan.Valid (p : Plan) (v : Nat → Nat) (x : Nat)
    (s : List Nat) (h : Nat) (t : Tree) : Prop where
  depth : p.len ≤ h
  mem : ∀ i, i < p.len → p.key i ∈ s
  target : ∃ j, j ≤ p.len ∧ p.place j = t ∧
    ∀ i, i < p.len → (v x ≥ v (p.key i) ↔ j ≤ i)

theorem Plan.Valid.push {p : Plan} {v : Nat → Nat} {x y h b : Nat}
    {s a : List Nat} {t : Tree} (ok : p.Valid v x s h t)
    (stop : Tree) (put : Tree → Tree) (bound : h+1 ≤ b)
    (sub : s ⊆ a) (root : y ∈ a) (top : ∀ z ∈ s, v z ≤ v y) :
    (p.new y stop put).Valid v x a b (if v x ≥ v y then stop else put t) := by
  refine ⟨Nat.le_trans (Nat.succ_le_succ ok.depth) bound,?_,?_⟩
  · rintro (_ | i) hi
    · exact root
    · exact sub (ok.mem _ (Nat.lt_of_succ_lt_succ hi))
  · obtain ⟨j,le,pos,ord⟩ := ok.target
    split
    next hv =>
      refine ⟨0,Nat.zero_le _,rfl,?_⟩
      rintro (_ | i) hi
      · exact iff_of_true hv (Nat.zero_le _)
      · have hz := top _ (ok.mem i (Nat.lt_of_succ_lt_succ hi))
        exact iff_of_true (Nat.le_trans hz hv) (Nat.zero_le _)
    next hv =>
      refine ⟨j+1,Nat.succ_le_succ le,congrArg put pos,?_⟩
      rintro (_ | i) hi
      · exact iff_of_false hv (Nat.not_succ_le_zero _)
      · exact (ord i (Nat.lt_of_succ_lt_succ hi)).trans Nat.succ_le_succ_iff.symm

/-- Search in an inclusive interval. -/
def search (p : Plan) (x lo hi : Nat) : Nat → Prog
  | 0 => .pure (p.place lo)
  | d+1 =>
    if lo < hi then
      let m := (lo+hi)/2
      .cmp x (p.key m) (search p x lo m d) (search p x (m+1) hi d)
    else .pure (p.place lo)

theorem search_spec {p : Plan} {x : Nat} {v : Nat → Nat} {j lo hi : Nat}
    {s : List Nat} (hx : x ∈ s) (mem : ∀ i, i < p.len → p.key i ∈ s)
    (ord : ∀ i, i < p.len → (v x ≥ v (p.key i) ↔ j ≤ i))
    (low : lo ≤ j) (high : j ≤ hi) (ok : hi ≤ p.len) {d : Nat}
    (width : hi-lo < 2^d) :
    (search p x lo hi d).run v = p.place j ∧
    (search p x lo hi d).cost v ≤ d ∧ (search p x lo hi d).Uses v s := by
  induction d generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at width
    rw [show lo = j by omega]
    exact ⟨rfl,Nat.zero_le _,trivial⟩
  | succ d ih =>
    rw [Nat.pow_succ] at width
    rw [search]
    split
    next diff =>
      let m := (lo+hi)/2
      have lt : m < p.len := by unfold m; omega
      by_cases a : v x ≥ v (p.key m)
      · obtain ⟨r,c,u⟩ := ih (lo:=lo) (hi:=m) low ((ord m lt).mp a)
          (Nat.le_of_lt lt) (by unfold m; omega)
        unfold m at a c
        simp only [Prog.run,Prog.cost,Prog.Uses,ite_eq_left a]
        exact ⟨r,by omega,hx,mem m lt,u⟩
      · have big := mt (ord m lt).mpr a
        obtain ⟨r,c,u⟩ := ih (lo:=m+1) (hi:=hi) (by omega) high ok (by unfold m; omega)
        unfold m at a c
        simp only [Prog.run,Prog.cost,Prog.Uses,ite_eq_right a]
        exact ⟨r,by omega,hx,mem m lt,u⟩
    next =>
      rw [show lo = j by omega]
      exact ⟨rfl,Nat.zero_le _,trivial⟩

end HeapBounds.Sift
