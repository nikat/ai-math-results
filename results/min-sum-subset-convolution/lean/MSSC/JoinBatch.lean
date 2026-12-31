import MSSC.JoinGroups

/-! Charge record scans once over all structural keys and visits
once per actual report. Only setup is charged for empty groups. -/
namespace MSSC.Covering.Join
open Mask RAM.Flow.OrderK

variable {n : Nat} {ks : List Nat}

private theorem singleton_filter (k : Nat) (nd : ks.Nodup) :
    (ks.filter (fun g => decide (k = g))).length = if k ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp
  | cons g ks ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons]
    by_cases eq : k = g
    · subst g
      simp [ih tail,off]
    · simp [eq,ih tail]

theorem atKey_sum {U : Type} (us : List U) (A : U → Nat) (nd : ks.Nodup) :
    (ks.map fun g => (atKey us A g).length).sum =
      (us.filter fun u => decide (A u ∈ ks)).length := by
  unfold atKey
  rw [filter_sum_swap us ks (fun g u => decide (A u = g))]
  simp only [singleton_filter _ nd]
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : A u ∈ ks <;> simp [h,Nat.add_comm]

theorem atKey_sum_le {U : Type} (us : List U) (A : U → Nat) (nd : ks.Nodup) :
    (ks.map fun g => (atKey us A g).length).sum ≤ us.length := by
  rw [atKey_sum us A nd]
  exact List.length_filter_le ..

theorem atKey_sum_eq {U : Type} (us : List U) (A : U → Nat) (nd : ks.Nodup)
    (cover : ∀ u ∈ us, A u ∈ ks) :
    (ks.map fun g => (atKey us A g).length).sum = us.length := by
  rw [atKey_sum us A nd,List.filter_eq_self.mpr (fun u hu => decide_eq_true (cover u hu))]

variable (m : MapSpec n) (a : Addr m.bits)

theorem leftGroup_sum_le (ts : List (Index n)) (nd : ks.Nodup) :
    (ks.map fun g => (leftGroup m a ts g).length).sum ≤ (leftList m a ts).length :=
  atKey_sum_le (leftList m a ts) (fun u => leftKey m a u.1 u.2) nd

theorem rightGroup_sum_le (js : List (Index n)) (nd : ks.Nodup) :
    (ks.map fun g => (rightGroup m a js g).length).sum ≤ (rightList m a js).length :=
  atKey_sum_le (rightList m a js) (fun v => rightKey m a v.1 v.2) nd

theorem leftGroup_sum (ts : List (Index n)) :
    ((List.range (2^n)).map fun g => (leftGroup m a ts g).length).sum =
      (leftList m a ts).length :=
  atKey_sum_eq (leftList m a ts) (fun u => leftKey m a u.1 u.2) List.nodup_range
    (fun u _ => List.mem_range.mpr (leftKey_lt m a u.1 u.2))

theorem rightGroup_sum (js : List (Index n)) :
    ((List.range (2^n)).map fun g => (rightGroup m a js g).length).sum =
      (rightList m a js).length :=
  atKey_sum_eq (rightList m a js) (fun v => rightKey m a v.1 v.2) List.nodup_range
    (fun v _ => List.mem_range.mpr (rightKey_lt m a v.1 v.2))

variable (Q : Nat) (X Y Z : Table n) (ts js : List (Index n))

def Covers (ks : List Nat) : Prop :=
  ∀ u ∈ leftList m a ts, ∀ v ∈ rightList m a js,
    leftKey m a u.1 u.2 = rightKey m a v.1 v.2 → leftKey m a u.1 u.2 ∈ ks

theorem cover_range : Covers m a ts js (List.range (2^n)) :=
  fun u _ _ _ _ => List.mem_range.mpr (leftKey_lt m a u.1 u.2)

def fullHits :=
  hitCount Q (leftList m a ts) (rightList m a js) (fun u => leftKey m a u.1 u.2)
    (fun v => rightKey m a v.1 v.2) (fun u => X u.1) (fun u => Z u.2) (fun v => Y v.1)

theorem groupCount_sum (nd : ks.Nodup) (cover : Covers m a ts js ks) :
    (ks.map (groupCount m a Q X Y Z ts js)).sum = fullHits m a Q X Y Z ts js :=
  (hitCount_grouped Q (leftList m a ts) (rightList m a js)
    (fun u => leftKey m a u.1 u.2) (fun v => rightKey m a v.1 v.2)
    (fun u => X u.1) (fun u => Z u.2) (fun v => Y v.1) ks nd cover).symm

def groupSize (g : Nat) :=
  (leftGroup m a ts g).length + (rightGroup m a js g).length

def recordCount :=
  (leftList m a ts).length + (rightList m a js).length

private theorem size_split (ks : List Nat) :
    (ks.map (groupSize m a ts js)).sum =
      (ks.map fun g => (leftGroup m a ts g).length).sum +
      (ks.map fun g => (rightGroup m a js g).length).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,ih,groupSize]
    omega

theorem groupSize_sum_le (nd : ks.Nodup) :
    (ks.map (groupSize m a ts js)).sum ≤ recordCount m a ts js := by
  rw [size_split]
  exact Nat.add_le_add (leftGroup_sum_le m a ts nd) (rightGroup_sum_le m a js nd)

theorem groupSize_sum :
    ((List.range (2^n)).map (groupSize m a ts js)).sum = recordCount m a ts js := by
  rw [size_split,leftGroup_sum,rightGroup_sum,recordCount]

/-- d radix digits, K setup instructions and v instructions per match.
These costs exclude generating the two input streams. -/
def groupWork (d K v g : Nat) :=
  let N := groupSize m a ts js g
  let C := groupCount m a Q X Y Z ts js g
  d*(40*N+16)+41*N+K+v*C

theorem work_sum (d K v : Nat) (ks : List Nat) :
    (ks.map (groupWork m a Q X Y Z ts js d K v)).sum =
      (d*40+41)*(ks.map (groupSize m a ts js)).sum +
      (d*16+K)*ks.length + v*(ks.map (groupCount m a Q X Y Z ts js)).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.map_cons,
      List.sum_cons,List.length_cons,Nat.mul_add (d*40+41),Nat.mul_succ (d*16+K),
      Nat.mul_add v,groupWork]
    dsimp only
    rw [Nat.add_mul (d*40) 41 (groupSize m a ts js k),Nat.mul_assoc d 40,
      Nat.mul_add d (40*groupSize m a ts js k) 16]
    omega

theorem work_le (d K v : Nat) (nd : ks.Nodup) (cover : Covers m a ts js ks) :
    (ks.map (groupWork m a Q X Y Z ts js d K v)).sum ≤
      (d*40+41)*recordCount m a ts js + (d*16+K)*ks.length + v*fullHits m a Q X Y Z ts js := by
  rw [work_sum,groupCount_sum m a Q X Y Z ts js nd cover]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (groupSize_sum_le m a ts js nd)) _) _

theorem work_all (d K v : Nat) :
    ((List.range (2^n)).map (groupWork m a Q X Y Z ts js d K v)).sum =
      (d*40+41)*recordCount m a ts js + (d*16+K)*2^n + v*fullHits m a Q X Y Z ts js := by
  rw [work_sum,groupSize_sum,groupCount_sum m a Q X Y Z ts js List.nodup_range
    (cover_range m a ts js),List.length_range]

theorem batch_work (d K : Nat) (nd : ks.Nodup) (cover : Covers m a ts js ks) :
    (ks.map (groupWork m a Q X Y Z ts js d K 9)).sum ≤
      (d*40+41)*recordCount m a ts js + (d*16+K)*ks.length + 9*fullHits m a Q X Y Z ts js :=
  work_le m a Q X Y Z ts js d K 9 nd cover

end MSSC.Covering.Join
