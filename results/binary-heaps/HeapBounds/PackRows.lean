import HeapBounds.PackColumn

/-! Cut the same path in a list of heaps of the same shape.
Each column uses only the comparisons on its exposed labels. -/

namespace HeapBounds.Repack
open HeapBounds.Tree

variable {N p j h : ℕ}

def Like (N : ℕ) (s : Tree) (ts : List Tree) : Prop :=
  ∀ t ∈ ts, t.shape = s.shape ∧ ∀ i ∈ t.keys, i < N
def Ordered (σ : Ranks N) (ts : List Tree) : Prop := ∀ t ∈ ts, t.Heap (value σ)

def splitAt (x : ℕ) (b : Bool) (s r : Tree) : Tree :=
  if b then node x r s else node x s r

theorem labels_list_cons (a : Tree) (ts : List Tree) :
    labels (a::ts) = lab a + labels ts := by simp [labels]

theorem cutList {s r : Tree} (x : ℕ) (b : Bool) (ts : List Tree) (pr : Perfect j r)
    (al : Like N (splitAt x b s r) ts) :
    ∃ (xs : List Item) (us : List Tree),
      xs.length = ts.length ∧ us.length = ts.length ∧ Safe N xs ∧ Column j xs ∧ Like N s us ∧
      tops xs + labels (sides xs) + labels us = labels ts ∧
      ∀ σ : Ranks N, Ordered σ ts → Guarded σ xs ∧ Ordered σ us := by
  induction ts with
  | nil =>
    refine ⟨[],[],rfl,rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [Safe,Column,Like,tops,sides,labels,Guarded,Ordered]
  | cons t ts ih =>
    obtain ⟨xs,us,sx,su,f,c,g,e,w⟩ := ih (fun a ha => al a (by simp [ha]))
    obtain ⟨sh,v⟩ := al t (by simp)
    have info : ∃ (z : Item) (a : Tree), z.1 < N ∧ Perfect j z.2 ∧
        (a.shape = s.shape ∧ ∀ i ∈ a.keys, i < N) ∧
        lab t = {z.1} + lab z.2 + lab a ∧
        ∀ σ : Ranks N, t.Heap (value σ) →
          (z.2.Heap (value σ) ∧ ∀ i ∈ z.2.keys, value σ i ≤ value σ z.1) ∧
          a.Heap (value σ) := by
      cases t with
      | nil => cases b <;> simp [splitAt,shape] at sh
      | node y l u =>
        cases b <;> simp [splitAt,shape] at sh
        · refine ⟨(y,u),l,v y (by simp [keys]),perfect_shape pr sh.2,
            ⟨sh.1,fun i hi => v i (by simp [keys,hi])⟩,?_,?_⟩
          · simp only [lab_node]; ac_rfl
          · exact fun σ ht => ⟨⟨ht.2.1,fun i hi => ht.2.2 i (by simp [hi])⟩,ht.1⟩
        · refine ⟨(y,l),u,v y (by simp [keys]),perfect_shape pr sh.1,
            ⟨sh.2,fun i hi => v i (by simp [keys,hi])⟩,?_,?_⟩
          · simp only [lab_node]; ac_rfl
          · exact fun σ ht => ⟨⟨ht.1,fun i hi => ht.2.2 i (by simp [hi])⟩,ht.2.1⟩
    obtain ⟨z,a,k,pt,sa,el,hh⟩ := info
    refine ⟨z::xs,a::us,by simp [sx],by simp [su],?_,?_,?_,?_,?_⟩
    · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
      · exact k
      · exact f i hi
    · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
      · exact pt
      · exact c i hi
    · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
      · exact sa
      · exact g i hi
    · simp only [tops_cons,sides_cons,labels_list_cons,labels_cons,el,← e]
      ac_rfl
    · intro σ ho
      obtain ⟨q,r⟩ := w σ (fun i hi => ho i (by simp [hi]))
      obtain ⟨q',r'⟩ := hh σ (ho _ (by simp))
      constructor
      · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
        · exact q'
        · exact q i hi
      · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
        · exact r'
        · exact r i hi

/-- Bound the sorting work and the reassembly credit separately. -/
def Handles (N p h i : ℕ) (s : Tree) : Prop :=
  ∀ ts : List Tree, Like N s ts → ts.length = count p →
    Can (fun _ : Ranks N => i * sortFee p) (fun σ a => Ordered σ ts →
      Packed σ (count p * (s.keys.length+1)) (count p)
        (i * restFee p h + 4 * count p) (labels ts) a)

theorem endColumn {s : Tree} (pr : Perfect j s) (hj : j ≤ 1) : Handles N p h 0 s := by
  intro ts al size
  apply Can.pure (↑ts,0)
  intro σ o
  have pt (t : Tree) (a : t ∈ ts) := perfect_shape pr (al _ a).1
  have ss : sides (ts.map fun t => (0,t)) = (ts : Multiset Tree) := by
    simp [sides,Function.comp_def]
  have col : Column j (ts.map fun t => (0,t)) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact pt _ ht
  obtain ⟨w,c⟩ := columnSum col
  rw [ss,List.length_map,size] at w c
  refine ⟨by simpa only [pr.count] using w,by simp [size],?_,by simp,?_⟩
  · simp only [c,zero_mul,zero_add]
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (by unfold fee; omega)
  · intro t ht
    have a : t ∈ ts := Multiset.mem_coe.mp ht
    rw [(pt t a).height]
    exact ⟨pt t a,o t a⟩

theorem nextColumn {s r : Tree} {i : ℕ} (x : ℕ) (b : Bool)
    (pr : Perfect j r) (hj : j ≤ h) (next : Handles N p h i s) :
    Handles N p h (i+1) (splitAt x b s r) := by
  intro ts al size
  obtain ⟨xs,us,sx,su,f,c,g,e,w⟩ := cutList x b ts pr al
  have a := packColumn xs c f (sx.trans size) hj
  have z := next us g (su.trans size)
  rw [show (fun _ : Ranks N => (i+1)*sortFee p) =
      fun _ => sortFee p + i*sortFee p by funext; ring]
  apply a.seq
  intro u _
  apply z.map (fun _ => le_rfl)
  intro v _
  refine ⟨(u.1+v.1,u.2+v.2),?_⟩
  intro σ hv hu o
  obtain ⟨gu,go⟩ := w σ o
  have a := (hu gu).add (hv go)
  have sz : (splitAt x b s r).keys.length+1 = 2^j+(s.keys.length+1) := by
    have := pr.count
    cases b <;> simp only [splitAt,keys,List.length_cons,List.length_append,
      Bool.false_eq_true,↓reduceIte] <;> omega
  rw [sz,Nat.mul_add,← e,show (i+1)*restFee p h+4*count p =
    restFee p h+(i*restFee p h+4*count p) by ring]
  simpa only [zero_add] using a

theorem groupRows {s : Tree} {i : ℕ} (hs : Complete i s) (hi : i ≤ h) : Handles N p h i s := by
  induction hs with
  | zero => exact endColumn .zero (by decide)
  | tip => exact endColumn (.step .zero .zero) (by decide)
  | @left i x l r _ pr ih => exact nextColumn x false pr (by omega) (ih (by omega))
  | @right i x l r pr _ ih => exact nextColumn x true pr hi (ih (by omega))

end HeapBounds.Repack
