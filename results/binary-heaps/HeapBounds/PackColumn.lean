import HeapBounds.PackOrder

/-! The shifted construction preserves width and comparison labels, and uses
one free label for every decrease of one in the number of pieces. -/

namespace HeapBounds.Repack

variable {N p j h : ℕ}

abbrev Stock := Multiset Tree × Multiset ℕ

structure Packed (σ : Ranks N) (w d b : ℕ) (xs : Multiset ℕ) (a : Stock) : Prop where
  span : width a.1 = w
  gap : a.1.card = a.2.card + d
  cost : allowance a.1 ≤ b
  used : labels a.1 + a.2 = xs
  ready : Ready a.1 (value σ)

theorem Packed.add {σ : Ranks N} {w d b r e c : ℕ} {xs ys : Multiset ℕ} {a u : Stock}
    (l : Packed σ w d b xs a) (g : Packed σ r e c ys u) :
    Packed σ (w+r) (d+e) (b+c) (xs+ys) (a.1+u.1,a.2+u.2) where
  span := by simp [l.span,g.span]
  gap := by simp [l.gap,g.gap]; omega
  cost := by simpa only [allowance_add] using Nat.add_le_add l.cost g.cost
  used := by simp only [labels_add,← l.used,← g.used]; ac_rfl
  ready := l.ready.add g.ready

theorem columnSum {xs : List Item} (col : Column j xs) :
    width (sides xs) = xs.length * 2^j ∧ allowance (sides xs) = xs.length * fee j := by
  induction xs with
  | nil => simp [sides,width,allowance]
  | cons a xs ih =>
    obtain ⟨w,c⟩ := ih (fun i hi => col i (by simp [hi]))
    simp only [sides_cons,width_cons,allowance_cons,(col a (by simp)).height,w,c,
      List.length_cons,Nat.succ_mul]
    omega

def count (p : ℕ) := 2^p + p
def sortFee (p : ℕ) := (p+1)*count p
def restFee (p h : ℕ) := fee (h+p) + p * fee h

/-- Group copies of a single side child. Exactly p side heaps remain
unmoved. Their guard keys can be used in the remaining joins. -/
theorem packColumn (xs : List Item) (col : Column j xs) (safe : Safe N xs)
    (size : xs.length = count p) (hj : j ≤ h) :
    Can (fun _ : Ranks N => sortFee p) (fun σ a => Guarded σ xs →
      Packed σ (count p * 2^j) 0 (restFee p h) (tops xs + labels (sides xs)) a) := by
  have lt := Nat.lt_two_pow_self (n:=p)
  have cap : xs.length ≤ 2^(p+1) := by rw [size,count,pow_succ]; omega
  apply (canSort (p+1) xs safe cap).map (by simp [sortFee,size])
  intro ys ex
  obtain ⟨_,perm,_⟩ := ex
  have e : ys.length = 2^p+p := perm.length_eq.trans size
  have col' : Column j ys := fun i hi => col _ (perm.mem_iff.mp hi)
  obtain ⟨t,pt,labt,ok⟩ := preorder (N:=N) p p ys col' le_rfl (by omega)
  refine ⟨(t ::ₘ sides (ys.take p),tops (ys.drop (2^p-1))),?_⟩
  intro σ hy guard
  have g : Guarded σ ys := fun i hi => guard i (perm.mem_iff.mp hi)
  have cut : (ys.take p).length = p := by simp [e]
  have ss : (ys.take p).Sublist ys := List.take_sublist p _
  obtain ⟨w,c⟩ := columnSum (j:=j) (xs:=ys.take p) (fun a ha => col' a (ss.subset ha))
  rw [cut] at w c
  constructor
  · simp only [width_cons,w,pt.height,count,pow_add]
    ring
  · simp only [Multiset.card_cons,sides,tops,Multiset.coe_card,List.length_map,cut,
      List.length_drop,e]
    omega
  · simp only [allowance_cons,c,pt.height,restFee,fee]
    gcongr
  · have a : tops (ys.take (2^p-1)) + tops (ys.drop (2^p-1)) = tops xs := by
      rw [← tops_append,List.take_append_drop]
      exact Multiset.coe_eq_coe.mpr (perm.map Prod.fst)
    have b : sides (ys.take p) + sides ((ys.drop p).take (2^p)) = sides xs := by
      rw [List.take_of_length_le (l:=ys.drop p) (i:=2^p) (by rw [List.length_drop,e]; omega),
          ← sides_append,List.take_append_drop]
      exact Multiset.coe_eq_coe.mpr (perm.map Prod.snd)
    simp only [labels_cons,labt,← a,← b,labels_add]
    ac_rfl
  · intro u hu
    change u ∈ t ::ₘ sides (ys.take p) at hu
    rcases Multiset.mem_cons.mp hu with rfl|hu
    · rw [pt.height]
      exact ⟨pt,(ok σ hy.2 g).1⟩
    · change u ∈ ((ys.take p).map Prod.snd : Multiset Tree) at hu
      have hu' : u ∈ (ys.take p).map Prod.snd := Multiset.mem_coe.mp hu
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu'
      have mem := ss.subset ha
      have t := col' a mem
      rw [t.height]
      exact ⟨t,(g a mem).1⟩

end HeapBounds.Repack
