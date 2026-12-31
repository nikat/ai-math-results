import MSSC.JoinReadout
import MSSC.JoinLists

/-! Concrete structural lists for rectangular allowed classes, and
the equality obtained by processing only one key at a time. -/
namespace MSSC.Covering.Join

open Mixed Mask RAM.Flow.OrderK

variable {n : Nat} {m : MapSpec n} {a : Addr m.bits} {r : Roles}
  {ts js : List (Index n)} {xs : List (Cut n)}

theorem Labels.reindex {allowedT allowedJ : Index n → Prop} {us vs zs zs' : List (Label n)}
    (h : Labels m a allowedT allowedJ us vs zs) (perm : zs'.Perm zs) :
    Labels m a allowedT allowedJ us vs zs' :=
  ⟨h.ndLeft,h.ndRight,perm.symm.nodup h.ndRecipient,h.memLeft,h.memRight,
    fun T J => perm.mem_iff.trans (h.memRecipient T J)⟩

def leftLists (m : MapSpec n) (ts : List (Index n)) : Lists m :=
  fun a => leftList m a ts

def rightLists (m : MapSpec n) (js : List (Index n)) : Lists m :=
  fun a => rightList m a js

theorem prepared (m : MapSpec n) (ht : ts.Nodup) (hj : js.Nodup)
    (perm : (recipients r xs).Perm (validLabels ts js)) :
    Prepared r m xs (leftLists m ts) (rightLists m js) :=
  prepared_of_labels r m fun a => (labels m a ht hj).reindex perm

theorem count_lists (r : Roles) (Q : Nat) (X Y Z : Table n) (cells : List (ProbeCell n))
    (i : Nat) (ts js : ProbeCell n → List (Index n))
    (ht : ∀ c ∈ cells, (ts c).Nodup) (hj : ∀ c ∈ cells, (js c).Nodup)
    (perm : ∀ c ∈ cells, (recipients r c.cuts).Perm (validLabels (ts c) (js c))) :
    ExactFilter.count Q (ExactFilter.Readout.moving r (event X Y Z) cells i) =
      (cells.map fun c => joined (c.masks i) Q X Y Z
        (leftLists (c.masks i) (ts c)) (rightLists (c.masks i) (js c))).sum :=
  count_reports r Q X Y Z cells i _ _ fun c hc =>
    prepared _ (ht c hc) (hj c hc) (perm c hc)

section Group
variable {U V : Type}

def atKey (us : List U) (A : U → Nat) (g : Nat) : List U :=
  us.filter fun x => decide (A x = g)

theorem mem_atKey {us : List U} {A : U → Nat} {g : Nat} {x : U} :
    x ∈ atKey us A g ↔ x ∈ us ∧ A x = g := by
  simp [atKey]

private theorem sum_plus (ks : List Nat) (f g : Nat → Nat) :
    (ks.map fun k => f k + g k).sum = (ks.map f).sum + (ks.map g).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_single_key (ks : List Nat) (k v : Nat)
    (nd : ks.Nodup) (support : 0 < v → k ∈ ks) :
    (ks.map fun g => if k = g then v else 0).sum = v := by
  induction ks with
  | nil =>
    have h : ¬0 < v := fun hv => by cases support hv
    simp; omega
  | cons g ks ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases eq : k = g
    · subst g
      have zero : (ks.map fun g => if k = g then v else 0) = List.replicate ks.length 0 := by
        apply List.map_eq_replicate_iff.mpr
        intro g hg
        exact ite_eq_right (fun e : k = g => absent (e.symm ▸ hg))
      rw [ite_eq_left rfl,zero,List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero]
    · rw [ite_eq_right eq,Nat.zero_add]
      exact ih tail fun hv => (List.mem_cons.mp (support hv)).resolve_left eq

/-- Covering all keys common to the two sides suffices. Extra keys
contribute zero. Repeated records on either side are counted separately. -/
theorem hitCount_grouped (Q : Nat) (us : List U) (vs : List V) (A : U → Nat) (B : V → Nat)
    (X Z : U → Int) (Y : V → Int) (ks : List Nat)
    (nd : ks.Nodup) (cover : ∀ u ∈ us, ∀ v ∈ vs, A u = B v → A u ∈ ks) :
    hitCount Q us vs A B X Z Y =
      (ks.map fun g => hitCount Q (atKey us A g) (atKey vs B g) A B X Z Y).sum := by
  induction us with
  | nil => simp [atKey,hitCount,List.map_const',List.sum_replicate_nat]
  | cons u us ih =>
    let p (v : V) := decide (A u = B v ∧ ExactFilter.hit Q (X u + Y v - Z u) = true)
    let c := vs.countP p
    have support (h : 0 < c) : A u ∈ ks := by
      obtain ⟨v,hv,test⟩ := List.countP_pos_iff.mp h
      exact cover u List.mem_cons_self v hv (of_decide_eq_true test).1
    have localCount : (atKey vs B (A u)).countP p = c := by
      rw [atKey,List.countP_filter]
      apply List.countP_congr
      intro v _
      simp only [Bool.and_eq_true,p,decide_eq_true_eq]
      exact ⟨And.left,fun h => ⟨h,h.1.symm⟩⟩
    let rest (g : Nat) := hitCount Q (atKey us A g) (atKey vs B g) A B X Z Y
    have step (g : Nat) :
        hitCount Q (atKey (u::us) A g) (atKey vs B g) A B X Z Y =
          (if A u = g then c else 0) + rest g := by
      by_cases eq : A u = g
      · subst g
        have h : atKey (u::us) A (A u) = u :: atKey us A (A u) :=
          List.filter_cons_of_pos (decide_eq_true rfl)
        rw [h,ite_eq_left rfl]
        exact congrArg (· + rest (A u)) localCount
      · have h : atKey (u::us) A g = atKey us A g :=
          List.filter_cons_of_neg (by simpa using eq)
        rw [h,ite_eq_right eq,Nat.zero_add]
    rw [funext step,sum_plus,sum_single_key _ _ _ nd support]
    exact congrArg (c + ·) (ih fun u' hu' => cover u' (List.mem_cons_of_mem _ hu'))

end Group

variable (m : MapSpec n) (a : Addr m.bits)

def leftGroup (ts : List (Index n)) (g : Nat) :=
  atKey (leftList m a ts) (fun u => leftKey m a u.1 u.2) g

def rightGroup (js : List (Index n)) (g : Nat) :=
  atKey (rightList m a js) (fun v => rightKey m a v.1 v.2) g

/-- The key fixes all but the coordinates outside D and outside g
on the left. The third class is then determined. -/
def groupDonors (g : Index n) :=
  choices (fun i => !m.D a i && !bitsOf g i) (fun i => m.D a i && bitsOf g i)

def targetOf (g E : Index n) :=
  mask fun i => if m.D a i then !bitsOf g i else bitsOf g i || bitsOf E i

/-- On the right only the positions inside D and outside g may vary. -/
def groupSeconds (g : Index n) :=
  choices (fun i => m.D a i && !bitsOf g i) (fun i => !m.D a i && bitsOf g i)

private theorem bitEq (f : Fin n → Bool) (g : Index n) :
    (mask f).val = g.val ↔ ∀ i, f i = bitsOf g i := by
  constructor
  · intro h i
    unfold bitsOf
    rw [←h,mask_bit]
  · intro h
    rw [funext h,mask_bitsOf]

private theorem leftCoord (d e t g : Bool) :
    ((if d then e = !t else (e = true → t = true)) ∧
     (if d then e else !e && t) = g) ↔
    (((!d && !g) = false → e = (d && g)) ∧ t = (if d then !g else g || e)) := by
  revert d e t g
  decide

private theorem rightCoord (d j k g : Bool) :
    ((k = true → d = true ∧ j = false) ∧ (if d then k else j) = g) ↔
    (((d && !g) = false → j = (!d && g)) ∧ k = (d && g)) := by
  revert d j k g
  decide

theorem mem_leftGroup (ts : List (Index n)) (g E T : Index n) :
    (E,T) ∈ leftGroup m a ts g.val ↔
      E ∈ groupDonors m a g ∧ T = targetOf m a g E ∧ m.valid E = true ∧ T ∈ ts := by
  rw [leftGroup,mem_atKey,leftList,mem_leftRows,mem_donors,left,leftKey,bitEq,
    groupDonors,mem_choices,targetOf,←Fin.val_inj (a:=T),eq_comm (a:=T.val),bitEq]
  have eq (i : Fin n) := leftCoord (m.D a i) (bitsOf E i) (bitsOf T i) (bitsOf g i)
  constructor
  · rintro ⟨⟨ht,l,v⟩,h⟩
    exact ⟨fun i => ((eq i).mp ⟨l i,h i⟩).1,fun i => ((eq i).mp ⟨l i,h i⟩).2.symm,v,ht⟩
  · rintro ⟨c,t,v,ht⟩
    exact ⟨⟨ht,(fun i => ((eq i).mpr ⟨c i,(t i).symm⟩).1),v⟩,
      fun i => ((eq i).mpr ⟨c i,(t i).symm⟩).2⟩

theorem mem_rightGroup (js : List (Index n)) (g J K : Index n) :
    (J,K) ∈ rightGroup m a js g.val ↔
      J ∈ groupSeconds m a g ∧ K = common m a g ∧ ¬m.fixed J a ∧ J ∈ js := by
  rw [rightGroup,mem_atKey,rightList,mem_expand,mem_keys,right,rightKey,bitEq,
    groupSeconds,mem_choices,common,←Fin.val_inj (a:=K),eq_comm (a:=K.val),bitEq]
  have eq (i : Fin n) := rightCoord (m.D a i) (bitsOf J i) (bitsOf K i) (bitsOf g i)
  constructor
  · rintro ⟨⟨hj,mv,r⟩,h⟩
    exact ⟨fun i => ((eq i).mp ⟨r i,h i⟩).1,fun i => ((eq i).mp ⟨r i,h i⟩).2.symm,mv,hj⟩
  · rintro ⟨c,k,mv,hj⟩
    exact ⟨⟨hj,mv,fun i => ((eq i).mpr ⟨c i,(k i).symm⟩).1⟩,
      fun i => ((eq i).mpr ⟨c i,(k i).symm⟩).2⟩

variable (Q : Nat) (X Y Z : Table n)

def groupCount (ts js : List (Index n)) (g : Nat) :=
  hitCount Q (leftGroup m a ts g) (rightGroup m a js g)
    (fun u => leftKey m a u.1 u.2) (fun v => rightKey m a v.1 v.2)
    (fun u => X u.1) (fun u => Z u.2) (fun v => Y v.1)

theorem joined_grouped (ts js : List (Index n)) (ks : Addr m.bits → List Nat)
    (nd : ∀ a ∈ addresses m.bits, (ks a).Nodup)
    (cover : ∀ a ∈ addresses m.bits,
      ∀ u ∈ leftList m a ts, ∀ v ∈ rightList m a js,
        leftKey m a u.1 u.2 = rightKey m a v.1 v.2 → leftKey m a u.1 u.2 ∈ ks a) :
    joined m Q X Y Z (leftLists m ts) (rightLists m js) =
      ((addresses m.bits).map fun a =>
        ((ks a).map (groupCount m a Q X Y Z ts js)).sum).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact hitCount_grouped Q (leftList m a ts) (rightList m a js)
    (fun u => leftKey m a u.1 u.2) (fun v => rightKey m a v.1 v.2)
    (fun u => X u.1) (fun u => Z u.2) (fun v => Y v.1) (ks a) (nd a ha) (cover a ha)

theorem count_grouped (r : Roles) (cells : List (ProbeCell n))
    (i : Nat) (ts js : ProbeCell n → List (Index n))
    (ht : ∀ c ∈ cells, (ts c).Nodup) (hj : ∀ c ∈ cells, (js c).Nodup)
    (perm : ∀ c ∈ cells, (recipients r c.cuts).Perm (validLabels (ts c) (js c))) :
    ExactFilter.count Q (ExactFilter.Readout.moving r (event X Y Z) cells i) =
      (cells.map fun c => ((addresses (c.masks i).bits).map fun a =>
        ((List.range (2^n)).map (groupCount (c.masks i) a Q X Y Z (ts c) (js c))).sum).sum).sum := by
  rw [count_lists r Q X Y Z cells i ts js ht hj perm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  exact joined_grouped (c.masks i) Q X Y Z (ts c) (js c) (fun _ => List.range (2^n))
    (fun _ _ => List.nodup_range)
    (fun a _ u _ _ _ _ => List.mem_range.mpr (leftKey_lt (c.masks i) a u.1 u.2))

end MSSC.Covering.Join
