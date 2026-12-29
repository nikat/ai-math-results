import ClockSpectra.GeneralSameDefs
import ClockSpectra.Profile
/-! Positive certificates for the same-stripe case. There are only
eight successful normalized profiles. The complete two-step descendant
list of the short witness is closed for each of them. -/
namespace ClockSpectra.Same
open Opposite Profile

def Shape.row (b : Shape) (r : Bool) : Pair :=
  let heavy := List.replicate b.l true ++ [false] ++ List.replicate b.m true ++ [false] ++
    List.replicate b.u true
  let light := List.replicate b.v true
  ⟨⟨r,if b.z then light else heavy,if b.z then heavy else light⟩,
    ⟨true,[],[true]⟩⟩

def Shape.start (b : Shape) (r : Bool) : Word :=
  let i := if b.size > 0 ∧ b.delta r < 0 then 1 else 0
  List.replicate i true ++ [false] ++ List.replicate (b.size - i) true

private def children (g : Pair) (w : Word) : List Word :=
  [child g false w,child g true w]

def Shape.nodes (b : Shape) (r : Bool) : List Word :=
  let g := b.row r
  let vs := children g (b.start r)
  vs ++ vs.flatMap (children g)

def Shape.cert (b : Shape) (r : Bool) : Bool :=
  let g := b.row r
  let vs := b.nodes r
  let w := b.start r
  decide (w.length ≤ 3) && root g w &&
    vs.all fun u => !(root g u) && decide (child g false u ∈ vs) && decide (child g true u ∈ vs)

set_option maxHeartbeats 2000000 in
private theorem checked : ∀ z r : Bool, ∀ l m u v : Fin 3,
    (Shape.mk z l m u v).hit r = true → (Shape.mk z l m u v).cert r = true := by
  decide +kernel

theorem Shape.cert_of_hit (b : Shape) {r : Bool} (h : b.hit r = true) : b.cert r = true := by
  have hs := b.size_of_hit h
  unfold Shape.size at hs
  exact checked b.z r ⟨b.l,by omega⟩ ⟨b.m,by omega⟩ ⟨b.u,by omega⟩ ⟨b.v,by omega⟩ h

variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {b : Shape}

def phys (P : Table α) (X Y : α) (w : Word) := w.flatMap fun i => if i then P Y else P X

theorem Data.phys_parity (h : Data P X Y E s b) (w : Word) :
    parity (phys P X Y w) = root (b.row (parity (P X))) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change parity ((if i then P Y else P X) ++ phys P X Y w) = _
    rw [parity_append,ih,root]
    cases i
    · rfl
    · simp [h.odd,Shape.row,Pair.get]

theorem Data.phys_child (h : Data P X Y E s b) (x : Bool) (w : Word) :
    sweep P (s ^^ x) (phys P X Y w) =
      phys P X Y (child (b.row (parity (P X))) x w) := by
  have power (i : Nat) : phys P X Y (List.replicate i true) = shifts P Y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [shifts_succ,List.replicate_succ,← ih]; rfl
  have app (u v : Word) : phys P X Y (u++v) = phys P X Y u ++ phys P X Y v :=
    List.flatMap_append
  have fst : phys P X Y [false] = P X := by simp [phys]
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change sweep P _ ((if i then P Y else P X) ++ phys P X Y w) = _
    rw [sweep_append,Bool.xor_assoc,ih,child,app]
    cases i
    · simp only [Bool.false_eq_true,ite_false,h.upper,Pair.get,Shape.row,Row.child]
      cases x <;> cases b.z <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,app,power,fst,pairBlock]
    · simp only [ite_true,h.lower]; cases x <;> simp [phys,h.odd,Pair.get,Shape.row,Row.child]


theorem Data.pulse (h : Data P X Y E s b) (hh : b.hit (parity (P X)) = true) :
    ∃ n, n ≤ 3 ∧ TokenLength P pulse n := by
  let r := parity (P X)
  let w := b.start r
  let S := b.nodes r
  have hc := b.cert_of_hit hh
  simp only [Shape.cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨hlen,hroot⟩,hnodes⟩ := hc
  have identity (u : Word) (hu : u ∈ S) : Realizes P (phys P X Y u) zero := by
    have paths (xs : List Bool) : ∃ t ∈ S, run P (phys P X Y u) xs = phys P X Y t := by
      induction xs generalizing u with
      | nil => exact ⟨u,hu,rfl⟩
      | cons x xs ih =>
        obtain ⟨y,rfl⟩ : ∃ y, x = (s ^^ y) := ⟨s ^^ x,by simp⟩
        rw [run,h.phys_child]
        cases y
        · exact ih _ (hnodes u hu).1.2
        · exact ih _ (hnodes u hu).2
    refine ⟨⟨(S.map (fun v => (phys P X Y v).length)).sum,fun xs => ?_⟩,fun xs => ?_⟩
    · obtain ⟨t,ht,he⟩ := paths xs
      rw [he]
      have le {i : Nat} {xs : List Nat} (hi : i ∈ xs) : i ≤ xs.sum := by
        induction xs with
        | nil => simp at hi
        | cons x xs ih =>
          rw [List.sum_cons]
          rcases List.mem_cons.mp hi with he|hu
          · omega
          · have := ih hu; omega
      exact le (List.mem_map.mpr ⟨t,ht,rfl⟩)
    · obtain ⟨t,ht,he⟩ := paths xs
      rw [he,h.phys_parity]
      exact (hnodes t ht).1.1
  have real : Realizes P (phys P X Y w) ClockSpectra.pulse := by
    refine realizes_iff.mpr ⟨(h.phys_parity _).trans hroot,fun x => ?_⟩
    obtain ⟨y,rfl⟩ : ∃ y, x = (s ^^ y) := ⟨s ^^ x,by simp⟩
    rw [h.phys_child]
    apply identity
    unfold S Shape.nodes
    exact List.mem_append_left _ (by cases y <;> simp [children,w,r])
  refine ⟨w.length,hlen,w.map (fun i => if i then Y else X),List.length_map _,?_⟩
  rw [List.flatMap_map]
  have he : (fun i : Bool => P (if i then Y else X)) = fun i => if i then P Y else P X :=
    by funext i; cases i <;> rfl
  rw [he]
  exact real

end ClockSpectra.Same
