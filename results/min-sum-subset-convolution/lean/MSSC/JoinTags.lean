import MSSC.EmitJoin
import MSSC.OrderStream

/-! A positive payload identifies the target and a nonpositive payload
identifies the right input. The pair uniquely specifies a recipient.
Its packed integer is a key, with no storage allocated by its value. -/
namespace MSSC.Covering.Join
open Mask RAM.Flow.OrderK

variable {n Q B : Nat}

def leftTag (x : Label n) : Int := 1 + (x.2.val : Int)

def rightTag (y : Label n) : Int := -(y.1.val : Int)

def recipientTag (z : Label n) : RAM.Flow.OrderK.Report :=
  (1 + (z.1.val : Int), -(z.2.val : Int))

theorem leftTag_pos (x : Label n) : 0 < leftTag x := by unfold leftTag; omega

theorem rightTag_nonpos (y : Label n) : rightTag y ≤ 0 := by unfold rightTag; omega

theorem taggedRows_small (m : MapSpec n) (a : Addr m.bits) (X Y Z : Table n)
    (xs ys : List (Label n)) (hx : ∀ i, (X i).natAbs ≤ 2^B)
    (hy : ∀ i, (Y i).natAbs ≤ 2^B) (hz : ∀ i, (Z i).natAbs ≤ 2^B) :
    Small (n+B+2) (taggedRows m a X Y Z xs ys leftTag rightTag) := by
  have mask : 2^n ≤ 2^(n+B+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have width : 2^B+2^B ≤ 2^(n+B+2) := by
    rw [←Nat.mul_two,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro e he
  rcases List.mem_append.mp he with l | r
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp l
    refine ⟨Nat.lt_of_lt_of_le (leftKey_lt m a x.1 x.2) mask,?_,?_⟩
    · exact Nat.le_trans (Int.natAbs_sub_le ..) (Nat.le_trans
        (Nat.add_le_add (hz x.2) (hx x.1)) width)
    · change (leftTag x).natAbs ≤ _
      unfold leftTag
      have := x.2.isLt
      omega
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp r
    refine ⟨Nat.lt_of_lt_of_le (rightKey_lt m a y.1 y.2) mask,?_,?_⟩
    · exact Nat.le_trans (hy y.1) (Nat.le_trans (Nat.le_add_right _ _) width)
    · change (rightTag y).natAbs ≤ _
      rw [rightTag,Int.natAbs_neg,Int.natAbs_natCast]
      exact Nat.le_trans (Nat.le_of_lt y.1.isLt) mask

def decodeTag (n : Nat) (e : RAM.Flow.OrderK.Report) : Label n :=
  (⟨(e.1-1).toNat % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
    ⟨(-e.2).toNat % 2^n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)

def tagOffset (n : Nat) (e : RAM.Flow.OrderK.Report) : Nat :=
  (e.1-1).toNat * 2^n + (-e.2).toNat

theorem recipientTag_values (z : Label n) :
    ((recipientTag z).1-1).toNat = z.1.val ∧ (-(recipientTag z).2).toNat = z.2.val := by
  simp [recipientTag] <;> omega

@[simp] theorem decodeTag_recipientTag (z : Label n) : decodeTag n (recipientTag z) = z := by
  obtain ⟨x,y⟩ := recipientTag_values z
  simp [decodeTag,x,y,Nat.mod_eq_of_lt z.1.isLt,Nat.mod_eq_of_lt z.2.isLt]

theorem recipientTag_inj {z t : Label n} (eq : recipientTag z = recipientTag t) : z = t := by
  simpa using congrArg (decodeTag n) eq

@[simp] theorem tagOffset_recipientTag (z : Label n) :
    tagOffset n (recipientTag z) = pack z.1 z.2 := by
  obtain ⟨x,y⟩ := recipientTag_values z
  rw [tagOffset,x,y,pack]

variable {m : MapSpec n} {a : Addr m.bits} {allowedT allowedJ : Index n → Prop}
  {xs ys zs : List (Label n)} (X Y Z : Table n)

theorem Labels.recipient_reports (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q) :
    (reports ((taggedRows m a X Y Z xs ys leftTag rightTag).map (convert pos))).Perm
      ((zs.filter (retain m a Q X Y Z)).map recipientTag) :=
  h.tagged_reports Q X Y Z pos leftTag rightTag
    (fun x _ => leftTag_pos x) (fun y _ => rightTag_nonpos y)

theorem Labels.decoded_reports (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q) :
    ((reports ((taggedRows m a X Y Z xs ys leftTag rightTag).map (convert pos))).map
      (decodeTag n)).Perm (zs.filter (retain m a Q X Y Z)) := by
  have eq := (h.recipient_reports X Y Z pos).map (decodeTag n)
  simpa [List.map_map,Function.comp_def] using eq

theorem Labels.offsets (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q) :
    ((reports ((taggedRows m a X Y Z xs ys leftTag rightTag).map (convert pos))).map
      (tagOffset n)).Perm ((zs.filter (retain m a Q X Y Z)).map fun z => pack z.1 z.2) := by
  have eq := (h.recipient_reports X Y Z pos).map (tagOffset n)
  simpa [List.map_map,Function.comp_def] using eq

theorem Labels.report_spec (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q)
    {e : RAM.Flow.OrderK.Report}
    (he : e ∈ reports ((taggedRows m a X Y Z xs ys leftTag rightTag).map (convert pos))) :
    let z := decodeTag n e
    z ∈ zs ∧ retain m a Q X Y Z z = true ∧ recipientTag z = e ∧
      (e.1-1).toNat = z.1.val ∧ (-e.2).toNat = z.2.val ∧
      tagOffset n e = pack z.1 z.2 ∧ tagOffset n e < 2^(2*n) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((h.recipient_reports X Y Z pos).mem_iff.mp he)
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hz
  obtain ⟨left,right⟩ := recipientTag_values z
  dsimp only
  rw [decodeTag_recipientTag,tagOffset_recipientTag]
  exact ⟨mem,hit,rfl,left,right,rfl,pack_lt _ _⟩

theorem Labels.offsets_nodup (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q) :
    ((reports ((taggedRows m a X Y Z xs ys leftTag rightTag).map (convert pos))).map
      (tagOffset n)).Nodup := by
  apply List.Nodup.perm _ (h.offsets X Y Z pos).symm
  apply List.Pairwise.map _ _ (List.filter_sublist.nodup h.ndRecipient)
  intro z t ne eq
  obtain ⟨l,r⟩ := (pack_eq ..).mp eq
  exact ne (Prod.ext l r)

end MSSC.Covering.Join
