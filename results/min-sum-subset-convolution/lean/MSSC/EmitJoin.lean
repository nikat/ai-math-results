import MSSC.EmitMath
import MSSC.JoinMatch

/-! Stable reporting and the occurrence join agree as multisets.
Different occurrences may have equal keys and even equal payloads. -/
namespace MSSC.RAM.Flow.OrderK

open MSSC.Covering.Join

variable {X Y : Type} {Q w : Nat}

/-- Project labels to the payloads actually written to the report tape. -/
def signedTags (l : X → Int) (r : Y → Int) (e : X × Y) : Report := (l e.1,r e.2)

def taggedPass (Q : Nat) (a : X → Nat) (b : Y → Nat)
    (x z : X → Int) (y : Y → Int) (i : X) (j : Y) :=
  decide (a i = b j ∧ ExactFilter.hit Q (x i+y j-z i) = true)

private theorem distribute (ys : List Y) (f : Y → List Report)
    (pass : Y → Bool) (payload : Y → Report) :
    (ys.flatMap (fun j => f j ++ if pass j then [payload j] else [])).Perm
      (((ys.filter pass).map payload) ++ ys.flatMap f) := by
  induction ys with
  | nil => exact .refl _
  | cons j ys ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    refine (ih.append_left _).trans ?_
    by_cases h : pass j = true
    · simp only [h,↓reduceIte,List.filter_cons_of_pos,List.map_cons,List.cons_append,
        List.append_assoc,List.nil_append]
      have p : (f j ++ (payload j :: (ys.filter pass).map payload)).Perm
          ((payload j :: (ys.filter pass).map payload) ++ f j) := List.perm_append_comm
      simpa only [List.append_assoc,List.cons_append] using p.append_right (ys.flatMap f)
    · rw [ite_eq_right h,List.filter_cons_of_neg h,List.append_nil]
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁:=f j) (l₂:=(ys.filter pass).map payload)).append_right (ys.flatMap f)

private theorem payload_order (xs : List X) (ys : List Y) (pass : X → Y → Bool)
    (l : X → Int) (r : Y → Int) :
    (ys.flatMap fun j => (((xs.filter (fun i => pass i j)).map l).reverse.map
      fun t => (t,r j))).Perm ((pairs xs ys pass).map (signedTags l r)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact .refl _
    | cons j ys ih => exact ih
  | cons i xs ih =>
    let f := fun j => (((xs.filter (fun t => pass t j)).map l).reverse.map fun t => (t,r j))
    have splitRow (j : Y) :
        (((i::xs).filter (fun t => pass t j)).map l).reverse.map (fun t => (t,r j)) =
          f j ++ if pass i j then [(l i,r j)] else [] := by
      cases h : pass i j <;> simp [f,h]
    simp only [splitRow]
    rw [pairs,List.flatMap_cons,List.map_append,List.map_map]
    exact (distribute ys f (pass i) (fun j => (l i,r j))).trans
      (List.Perm.append_left _ ih)

theorem reports_tagged (pos : 0 < Q) (xs : List X) (ys : List Y) (a : X → Nat) (b : Y → Nat)
    (x z : X → Int) (y : Y → Int) (l : X → Int) (r : Y → Int)
    (left : ∀ i ∈ xs, 0 < l i) (right : ∀ j ∈ ys, r j ≤ 0) :
    (reports ((tagged xs ys a b x z y l r).map (convert pos))).Perm
      ((pairs xs ys (taggedPass Q a b x z y)).map (signedTags l r)) := by
  let L := fun i => convert pos (a i,z i-x i,l i)
  let R := fun j => convert pos (b j,y j,r j)
  rw [tagged,List.map_append,List.map_map,List.map_map]
  change (reports (xs.map L ++ ys.map R)).Perm _
  have hp (e : Entry) (he : e ∈ xs.map L) : 0 < e.2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact left i hi
  have hn (e : Entry) (he : e ∈ ys.map R) : e.2 ≤ 0 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact right j hj
  have eq (j : Y) :
      positives (xs.map L) (R j).1 =
        ((xs.filter (fun i => taggedPass Q a b x z y i j)).map l).reverse := by
    rw [positives,List.filter_map,List.map_map]
    apply congrArg List.reverse
    change List.map l _ = _
    apply congrArg (List.map l)
    apply List.filter_congr
    intro i hi
    have matched : (L i).1 = (R j).1 ↔
        a i = b j ∧ ExactFilter.hit Q (x i+y j-z i) = true := by
      rw [eq_comm]
      have core := convert_eq pos (a i,z i-x i,l i) (b j,y j,r j)
      dsimp only at core
      rw [show y j - (z i-x i) = x i+y j-z i by omega] at core
      exact core
    simp only [Function.comp_apply,taggedPass,matched,show (L i).2 = l i from rfl,
      left i hi,and_true]
  rw [reports_append hp hn,List.flatMap_map]
  simp only [eq]
  exact payload_order xs ys (taggedPass Q a b x z y) l r

theorem emit_tagged (pos : 0 < Q) (xs : List X) (ys : List Y) (a : X → Nat) (b : Y → Nat)
    (x z : X → Int) (y : Y → Int) (l : X → Int) (r : Y → Int)
    (left : ∀ i ∈ xs, 0 < l i) (right : ∀ j ∈ ys, r j ≤ 0)
    (bound : ∀ e ∈ (tagged xs ys a b x z y l r).map (convert pos), e.1 < 2^w) :
    ((arrange ((tagged xs ys a b x z y l r).map (convert pos)) w).foldl
      emitStep startEmit).output.Perm ((pairs xs ys (taggedPass Q a b x z y)).map (signedTags l r)) := by
  refine List.Perm.trans ?_ (reports_tagged pos xs ys a b x z y l r left right)
  rw [tagged,List.map_append] at bound ⊢
  refine (emit_arrange ?_ ?_ bound).1
  · intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact left i hi
  · intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact right j hj

end MSSC.RAM.Flow.OrderK

namespace MSSC.Covering.Join

open Mask RAM.Flow.OrderK

variable {n k : Nat} (m : MapSpec n) (a : Addr m.bits)
  (Q : Nat) (X Y Z : Index n → Int)

def taggedRows (xs ys : List (Label n)) (l r : Label n → Int) :=
  tagged xs ys (fun i => leftKey m a i.1 i.2) (fun j => rightKey m a j.1 j.2)
    (fun i => X i.1) (fun i => Z i.2) (fun j => Y j.1) l r

theorem taggedRows_lt (xs ys : List (Label n)) (l r : Label n → Int)
    (pos : 0 < Q) (fits : Q ≤ 2^k) :
    ∀ e ∈ (taggedRows m a X Y Z xs ys l r).map (convert pos), e.1 < 2^(n+k) := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  rw [Nat.pow_add]
  refine Nat.lt_of_lt_of_le (convert_lt pos ?_) (Nat.mul_le_mul_left _ fits)
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact leftKey_lt m a i.1 i.2
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact rightKey_lt m a j.1 j.2

variable {m a} {allowedT allowedJ : Index n → Prop} {xs ys zs : List (Label n)}

theorem Labels.tagged_reports (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q)
    (l r : Label n → Int) (hl : ∀ x ∈ xs, 0 < l x) (hr : ∀ y ∈ ys, r y ≤ 0) :
    (reports ((taggedRows m a X Y Z xs ys l r).map (convert pos))).Perm
      ((zs.filter (retain m a Q X Y Z)).map fun z => signedTags l r (records m a z)) := by
  have pass := (h.perm Q X Y Z).map (signedTags l r)
  rw [List.map_map] at pass
  exact (reports_tagged pos xs ys _ _ _ _ _ l r hl hr).trans pass

theorem Labels.tagged_emit (h : Labels m a allowedT allowedJ xs ys zs) (pos : 0 < Q)
    (l r : Label n → Int) (hl : ∀ x ∈ xs, 0 < l x) (hr : ∀ y ∈ ys, r y ≤ 0)
    (fits : Q ≤ 2^k) :
    ((arrange ((taggedRows m a X Y Z xs ys l r).map (convert pos)) (n+k)).foldl
      emitStep startEmit).output.Perm
      ((zs.filter (retain m a Q X Y Z)).map fun z => signedTags l r (records m a z)) := by
  have pass := (h.perm Q X Y Z).map (signedTags l r)
  rw [List.map_map] at pass
  exact (emit_tagged pos xs ys _ _ _ _ _ l r hl hr
    (taggedRows_lt m a Q X Y Z xs ys l r pos fits)).trans pass

end MSSC.Covering.Join
