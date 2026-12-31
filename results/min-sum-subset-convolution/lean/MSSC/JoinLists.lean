import MSSC.JoinMatch

/-! Generate the two structural lists by branching only on free
coordinates. The recipient list is used solely in the specification. -/
namespace MSSC.Covering.Join
open Mask

variable {n : Nat}

def pop (f : Fin n → Bool) : Nat := (List.ofFn f).countP id

private def prepend (b : Bool) (x : Index n) : Index (n+1) :=
  mask (fun i => Fin.cases (motive:=fun _ => Bool) b (bitsOf x) i)

private theorem prepend_zero (b : Bool) (x : Index n) : bitsOf (prepend b x) 0 = b := by
  rw [bitsOf,prepend,mask_bit]; rfl

private theorem prepend_succ (b : Bool) (x : Index n) (i : Fin n) :
    bitsOf (prepend b x) i.succ = bitsOf x i := by
  rw [bitsOf,prepend,mask_bit]; rfl

/-- Coordinates flagged in f are free. At the others the supplied
default fixes the bit, with no scan over invalid masks. -/
def choices : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → List (Index n)
  | 0, _, _ => [mask Fin.elim0]
  | k+1, f, d =>
    let tail := choices (fun i : Fin k => f i.succ) (fun i => d i.succ)
    if f 0 then tail.map (prepend false) ++ tail.map (prepend true)
    else tail.map (prepend (d 0))

theorem choices_length (f d : Fin n → Bool) : (choices f d).length = 2^pop f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choices,pop,List.ofFn_succ,List.countP_cons,id]
    cases f 0 <;> simp [ih,pop,Nat.pow_succ,Nat.mul_two]

private theorem prepend_nodup {xs : List (Index n)} (nd : xs.Nodup) (b : Bool) :
    (xs.map (prepend b)).Nodup := by
  apply List.Pairwise.map _ _ nd
  intro u v ne eq
  apply ne
  apply index_ext
  intro i
  exact (prepend_succ b u i).symm.trans (by rw [eq,prepend_succ]; rfl)

theorem choices_nodup (f d : Fin n → Bool) : (choices f d).Nodup := by
  induction n with
  | zero => simp [choices]
  | succ k ih =>
    have nd := ih (fun i => f i.succ) (fun i => d i.succ)
    rw [choices]
    dsimp only
    split
    · refine List.nodup_append.mpr ⟨prepend_nodup nd _,prepend_nodup nd _,?_⟩
      intro u hu v hv eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      have h := congrArg (fun t => bitsOf t 0) eq
      rw [prepend_zero,prepend_zero] at h
      contradiction
    · exact prepend_nodup nd _

private def drop (x : Index (n+1)) : Index n :=
  mask (fun i => bitsOf x i.succ)

private theorem drop_bit (x : Index (n+1)) (i : Fin n) :
    bitsOf (drop x) i = bitsOf x i.succ := mask_bit _ _

private theorem mem_prepend (xs : List (Index n)) (b : Bool) (x : Index (n+1)) :
    x ∈ xs.map (prepend b) ↔ bitsOf x 0 = b ∧ drop x ∈ xs := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have eq : drop (prepend b y) = y :=
      index_ext fun i => (drop_bit _ i).trans (prepend_succ _ _ _)
    exact ⟨prepend_zero b y,eq.symm ▸ hy⟩
  · rintro ⟨hb,hd⟩
    refine List.mem_map.mpr ⟨_,hd,index_ext ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (prepend_zero b _).trans hb.symm
    | succ j => exact (prepend_succ _ _ _).trans (drop_bit _ j)

theorem mem_choices (f d : Fin n → Bool) (x : Index n) :
    x ∈ choices f d ↔ ∀ i, f i = false → bitsOf x i = d i := by
  induction n with
  | zero =>
    have eq : x = mask (n:=0) Fin.elim0 := index_ext fun i => Fin.elim0 i
    exact ⟨fun _ i => Fin.elim0 i,fun _ => by rw [eq,choices]; exact List.mem_cons_self⟩
  | succ k ih =>
    rw [choices,Fin.forall_fin_succ]
    cases f 0 <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.mem_append,
      mem_prepend,ih,drop_bit]
    · simp
    · cases bitsOf x 0 <;> simp

variable (m : MapSpec n) (a : Addr m.bits)

def donorFree (T : Index n) (i : Fin n) : Bool := !m.D a i && bitsOf T i

def keyFree (J : Index n) (i : Fin n) : Bool := m.D a i && !bitsOf J i

def rawDonors (T : Index n) : List (Index n) :=
  choices (donorFree m a T) (fun i => m.D a i && !bitsOf T i)

def donors (T : Index n) : List (Index n) := (rawDonors m a T).filter m.valid

def keys (J : Index n) : List (Index n) :=
  if m.fixed J a then [] else choices (keyFree m a J) (fun _ => false)

theorem rawDonors_length (T : Index n) : (rawDonors m a T).length = 2^pop (donorFree m a T) :=
  choices_length _ _

theorem donors_length (T : Index n) : (donors m a T).length ≤ 2^pop (donorFree m a T) :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (rawDonors_length m a T))

theorem keys_length (J : Index n) :
    (keys m a J).length = if m.fixed J a then 0 else 2^pop (keyFree m a J) := by
  unfold keys
  split
  · rfl
  · exact choices_length _ _

theorem donors_nodup (T : Index n) : (donors m a T).Nodup :=
  List.filter_sublist.nodup (choices_nodup _ _)

theorem keys_nodup (J : Index n) : (keys m a J).Nodup := by
  unfold keys
  split
  · exact List.nodup_nil
  · exact choices_nodup _ _

theorem mem_rawDonors (E T : Index n) : E ∈ rawDonors m a T ↔ left m a E T := by
  rw [rawDonors,mem_choices,left]
  apply forall_congr'
  intro i
  unfold donorFree
  cases m.D a i <;> cases bitsOf T i <;> cases bitsOf E i <;> decide

theorem mem_donors (E T : Index n) :
    E ∈ donors m a T ↔ left m a E T ∧ m.valid E = true := by
  rw [donors,List.mem_filter,mem_rawDonors]

theorem mem_keys (J K : Index n) : K ∈ keys m a J ↔ right m a J K := by
  unfold keys right
  split
  · next eq => simp [eq]
  · next ne =>
      rw [mem_choices,and_iff_right ne]
      apply forall_congr'
      intro i
      unfold keyFree
      cases m.D a i <;> cases bitsOf J i <;> cases bitsOf K i <;> decide

def expand (ts : List (Index n)) (f : Index n → List (Index n)) : List (Label n) :=
  ts.flatMap (fun t => (f t).map (Prod.mk t))

theorem mem_expand (ts : List (Index n)) (f : Index n → List (Index n)) (t x : Index n) :
    (t,x) ∈ expand ts f ↔ t ∈ ts ∧ x ∈ f t := by
  simp [expand]

theorem expand_length (ts : List (Index n)) (f : Index n → List (Index n)) :
    (expand ts f).length = (ts.map fun t => (f t).length).sum := by
  simp only [expand,List.length_flatMap,List.length_map]

theorem expand_nodup {ts : List (Index n)} {f : Index n → List (Index n)}
    (ht : ts.Nodup) (hf : ∀ t ∈ ts, (f t).Nodup) : (expand ts f).Nodup := by
  induction ts with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp ht
    rw [expand,List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih tail (fun u hu => hf _ (List.mem_cons_of_mem _ hu)),?_⟩
    · exact List.Pairwise.map _ (fun _ _ ne eq => ne (Prod.mk.inj eq).2)
        (hf t List.mem_cons_self)
    · intro a ha b hb eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      subst b
      exact absent ((mem_expand ts f t x).mp hb).1

/-- Donors are supplied by a local generator for each allowed T.
The default generator is replaceable by a size-restricted one. -/
def leftRows (ts : List (Index n)) (gen : Index n → List (Index n)) : List (Label n) :=
  (expand ts gen).map Prod.swap

theorem mem_leftRows (ts : List (Index n)) (gen : Index n → List (Index n)) (E T : Index n) :
    (E,T) ∈ leftRows ts gen ↔ T ∈ ts ∧ E ∈ gen T := by
  rw [leftRows,List.mem_map,←mem_expand]
  constructor
  · rintro ⟨⟨t,e⟩,h,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact h
  · exact fun h => ⟨_,h,rfl⟩

def validLabels (ts js : List (Index n)) :=
  pairs ts js (fun T J => decide (Valid T J))

variable {ts js : List (Index n)}

/-- The proof needs only the support and uniqueness of the generated
records at keys occurring in the two allowed lists. -/
theorem labels_of (ht : ts.Nodup) (hj : js.Nodup)
    {genL genR : Index n → List (Index n)}
    (dl : ∀ T ∈ ts, (genL T).Nodup) (dr : ∀ J ∈ js, (genR J).Nodup)
    (ml : ∀ T ∈ ts, ∀ E, E ∈ genL T ↔ left m a E T ∧ m.valid E = true)
    (mr : ∀ J ∈ js, ∀ K, K ∈ genR J ↔ right m a J K) :
    Labels m a (· ∈ ts) (· ∈ js) (leftRows ts genL) (expand js genR) (validLabels ts js) := by
  refine ⟨?_,expand_nodup hj dr,pairs_nodup ht hj,?_,?_,?_⟩
  · apply List.Pairwise.map Prod.swap _ (expand_nodup ht dl)
    intro u v ne eq
    exact ne (congrArg Prod.swap eq)
  · intro E T
    rw [mem_leftRows]
    constructor
    · rintro ⟨hT,hE⟩
      obtain ⟨l,v⟩ := (ml _ hT E).mp hE
      exact ⟨l,v,hT⟩
    · rintro ⟨l,v,hT⟩
      exact ⟨hT,(ml _ hT E).mpr ⟨l,v⟩⟩
  · intro J K
    rw [mem_expand]
    exact ⟨fun h => ⟨(mr _ h.1 K).mp h.2,h.1⟩,fun h => ⟨h.2,(mr _ h.2 K).mpr h.1⟩⟩
  · intro T J
    rw [validLabels,mem_pairs,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

def leftList (ts : List (Index n)) := leftRows ts (donors m a)

def rightList (js : List (Index n)) := expand js (keys m a)

theorem labels (ht : ts.Nodup) (hj : js.Nodup) :
    Labels m a (· ∈ ts) (· ∈ js) (leftList m a ts) (rightList m a js) (validLabels ts js) :=
  labels_of m a ht hj (fun T _ => donors_nodup m a T) (fun J _ => keys_nodup m a J)
    (fun T _ E => mem_donors m a E T) (fun J _ K => mem_keys m a J K)

theorem leftList_length (ts : List (Index n)) :
    (leftList m a ts).length =
      (ts.map fun T => (rawDonors m a T).countP m.valid).sum := by
  simp only [leftList,leftRows,List.length_map,expand_length,donors,List.countP_eq_length_filter]

theorem leftList_le (ts : List (Index n)) :
    (leftList m a ts).length ≤ (ts.map fun T => 2^pop (donorFree m a T)).sum := by
  rw [leftList,leftRows,List.length_map,expand_length]
  induction ts with
  | nil => exact Nat.le_refl _
  | cons T ts ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (donors_length m a T) ih

theorem rightList_length (js : List (Index n)) :
    (rightList m a js).length =
      (js.map fun J => if m.fixed J a then 0 else 2^pop (keyFree m a J)).sum := by
  simp only [rightList,expand_length,keys_length]

end MSSC.Covering.Join
