import MSSC.JoinBits
import MSSC.JoinReindex
import MSSC.OrderResidual

/-! For a fixed address the two sorted lists recover exactly the
passing moving occurrences. Labels distinguish equal numerical values
and no enumeration order is prescribed. -/
namespace MSSC.Covering.Join

open Mask RAM.Flow.OrderK

abbrev Label (n : Nat) := Index n × Index n

variable {n : Nat}

/-- Label orders are (E,T), (J,K) and (T,J) respectively. -/
structure Labels (m : MapSpec n) (a : Addr m.bits) (allowedT allowedJ : Index n → Prop)
    (xs ys zs : List (Label n)) : Prop where
  ndLeft : xs.Nodup
  ndRight : ys.Nodup
  ndRecipient : zs.Nodup
  memLeft : ∀ E T, (E,T) ∈ xs ↔ left m a E T ∧ m.valid E = true ∧ allowedT T
  memRight : ∀ J K, (J,K) ∈ ys ↔ right m a J K ∧ allowedJ J
  memRecipient : ∀ T J, (T,J) ∈ zs ↔ Valid T J ∧ allowedT T ∧ allowedJ J

variable (m : MapSpec n) (a : Addr m.bits)

def donor (z : Label n) := m.first (other z.1 z.2) z.2 a

def records (z : Label n) : Label n × Label n :=
  ((donor m a z,z.1),(z.2,common m a (donor m a z)))

theorem records_injective {z z' : Label n} (eq : records m a z = records m a z') :
    z = z' := congrArg (fun u : Label n × Label n => (u.1.2,u.2.1)) eq

variable (Q : Nat) (X Y Z : Index n → Int)

def passes (x y : Label n) : Bool :=
  decide (leftKey m a x.1 x.2 = rightKey m a y.1 y.2 ∧
    ExactFilter.hit Q (X x.1+Y y.1-Z x.2) = true)

def retain (z : Label n) : Bool :=
  decide (¬m.fixed z.2 a ∧ m.valid (donor m a z) = true ∧
    ExactFilter.hit Q (X (donor m a z)+Y z.2-Z z.1) = true)

variable {m a} {allowedT allowedJ : Index n → Prop} {xs ys zs : List (Label n)}

theorem Labels.exact (h : Labels m a allowedT allowedJ xs ys zs) :
    Exact xs ys zs (passes m a Q X Y Z) (retain m a Q X Y Z) (records m a) := by
  constructor
  · rintro ⟨E,T⟩ ⟨J,K⟩
    rw [h.memLeft,h.memRight,passes,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨l,v,ht⟩,⟨r,hj⟩,eq,hit⟩
      obtain ⟨leg,he,mov,hk⟩ := (match_iff m a E T J K).mp ⟨l,r,eq⟩
      subst K E
      exact ⟨(T,J),(h.memRecipient T J).mpr ⟨leg,ht,hj⟩,decide_eq_true ⟨mov,v,hit⟩,rfl⟩
    · rintro ⟨⟨T',J'⟩,mem,kept,eq⟩
      obtain ⟨leg,ht,hj⟩ := (h.memRecipient _ _).mp mem
      obtain ⟨mov,v,hit⟩ := of_decide_eq_true kept
      simp only [records,Prod.mk.injEq] at eq
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := eq
      obtain ⟨l,r,k⟩ := (match_iff m a (donor m a (T',J')) T' J' _).mpr ⟨leg,rfl,mov,rfl⟩
      exact ⟨⟨l,v,ht⟩,⟨r,hj⟩,k,hit⟩
  · exact fun _ _ _ _ _ _ => records_injective m a

theorem Labels.perm (h : Labels m a allowedT allowedJ xs ys zs) :
    (pairs xs ys (passes m a Q X Y Z)).Perm
      ((zs.filter (retain m a Q X Y Z)).map (records m a)) :=
  (h.exact Q X Y Z).perm h.ndLeft h.ndRight h.ndRecipient

theorem Labels.count (h : Labels m a allowedT allowedJ xs ys zs) :
    hitCount Q xs ys (fun x => leftKey m a x.1 x.2) (fun y => rightKey m a y.1 y.2)
      (fun x => X x.1) (fun x => Z x.2) (fun y => Y y.1) =
      zs.countP (retain m a Q X Y Z) :=
  (h.exact Q X Y Z).count h.ndLeft h.ndRight h.ndRecipient

/-- The signs can also encode the identities of the records. -/
theorem Labels.tagged_count (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q)
    (l r : Label n → Int) (hl : ∀ x ∈ xs, 0 < l x) (hr : ∀ y ∈ ys, r y ≤ 0) :
    pairCount ((tagged xs ys (fun x => leftKey m a x.1 x.2) (fun y => rightKey m a y.1 y.2)
      (fun x => X x.1) (fun x => Z x.2) (fun y => Y y.1) l r).map (convert pos)) =
      zs.countP (retain m a Q X Y Z) :=
  (pairCount_tagged pos xs ys _ _ _ _ _ l r hl hr).trans (h.count Q X Y Z)

/-- Return passing donor, right input and target labels, with every
multiplicity preserved even after discarding the auxiliary key. -/
theorem Labels.project (h : Labels m a allowedT allowedJ xs ys zs) :
    ((pairs xs ys (passes m a Q X Y Z)).map fun xy => (xy.1.1,xy.2.1,xy.1.2)).Perm
      ((zs.filter (retain m a Q X Y Z)).map fun z => (donor m a z,z.2,z.1)) :=
  (h.exact Q X Y Z).project h.ndLeft h.ndRight h.ndRecipient
    (fun x y => (x.1,y.1,x.2)) (fun z => (donor m a z,z.2,z.1)) (fun _ _ _ => rfl)

end MSSC.Covering.Join
