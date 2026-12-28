import DualColoring.RowRAM

/-!
# Computing row operands from a bank of scalar points

An arithmetic RAM needs no primitive division. Over a field enumerated by
a list of length q, any fixed unary operation agrees with an interpolated
polynomial of degree below q. Horner evaluation takes at most 2q arithmetic
instructions. In particular this works at zero for totalized inversion.

The resulting bound for one direction of the row schedule is
t²(1+2q) scalar instructions, including preparation of both operands of
each row. All rows may share the same input point registers.
-/

namespace DualColoring.RAM
open Lean.Grind Square Projection Interpolation

variable {Ω F : Type} [Field F] {A : Mem Ω F} {x : Ω → F}

private theorem horner (hx : A.Has x) (p : List F) :
    Build A (p.length*2) (fun B => B.Has (fun w => form p (x w))) := by
  induction p with
  | nil => exact Build.pure (Has.lit A 0)
  | cons a p ih =>
    rw [List.length_cons, Nat.succ_mul, show (2 : Nat) = 1+1 from rfl]
    refine ih.bind fun _ e h => ?_
    exact (Build.mul (hx.mono e) h).bind fun B _ y => Build.add (Has.lit B a) y

/-- Compiling a fixed unary field operation to additions and multiplications. -/
theorem Build.unary (ct : ∀ a : F, a+a=0) (values : List F)
    (nd : values.Nodup) (full : ∀ a, a ∈ values)
    (f : F → F) (hx : A.Has x) :
    Build A (values.length*2) (fun B => B.Has (fun w => f (x w))) := by
  let p := interpolate id values (values.map f)
  have ev : values.map (fun u => form p u) = values.map f :=
    eval_interpolate (id : F → F) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      ct ct nd (List.length_map _)
  have at_x (w : Ω) : form p (x w) = f (x w) :=
    List.map_eq_map_iff.mp ev _ (full _)
  have len : p.length = values.length := interpolate_length id (List.length_map _)
  simpa only [len, at_x] using horner hx p

private def Prepared (A : Mem Ω F) (c : Nat) (ms : Ω → List (Move F)) :=
  ∀ r, Build A c (fun B =>
    B.Has (fun w => (rowAt (ms w) r).c) ∧ B.Has (fun w => (rowAt (ms w) r).d))

variable {cost n : Nat} {ms ns : Ω → List (Move F)}

private theorem Prepared.nil : Prepared A cost (fun _ => []) := by
  intro r
  simp only [rowAt, List.getElem?_nil, Option.getD_none]
  exact (Build.pure (P := fun B : Mem Ω F =>
    B.Has (fun _ => 0) ∧ B.Has (fun _ => 0))
    ⟨Has.lit A 0, Has.lit A 0⟩).weaken (Nat.zero_le _)

private theorem Prepared.cons (hm : Prepared A cost ms) (m : Ω → Move F)
    (h : Build A cost (fun B => B.Has (fun w => (m w).c) ∧ B.Has (fun w => (m w).d))) :
    Prepared A cost (fun w => m w :: ms w) := by
  intro r
  cases r with
  | zero => exact h
  | succ r => exact hm r

private theorem Prepared.append (hm : Prepared A cost ms) (hn : Prepared A cost ns)
    (len : ∀ w, (ms w).length = n) :
    Prepared A cost (fun w => ms w ++ ns w) := by
  intro r
  by_cases h : r < n
  · have lt (w : Ω) : r < (ms w).length := by rw [len]; exact h
    simp only [rowAt, List.getElem?_append_left (lt _)]
    exact hm r
  · have le (w : Ω) : (ms w).length ≤ r := by rw [len]; omega
    simp only [rowAt, List.getElem?_append_right (le _), len]
    exact hn (r-n)

private theorem Prepared.reverse (hm : Prepared A cost ms)
    (len : ∀ w, (ms w).length = n) :
    Prepared A cost (fun w => (ms w).reverse) := by
  intro r
  by_cases h : r < n
  · have lt (w : Ω) : r < (ms w).length := by rw [len]; exact h
    simp only [rowAt, List.getElem?_reverse (lt _), len]
    exact hm (n-1-r)
  · have le (w : Ω) : (ms w).reverse.length ≤ r := by rw [List.length_reverse,len]; omega
    simp only [rowAt, List.getElem?_eq_none (le _)]
    simpa only [rowAt, List.getElem?_nil] using
      (Prepared.nil (A := A) (cost := cost)) r

private theorem near (hx : A.Has x) (i n : Nat) :
    Prepared A cost (fun w => Move.adjacent (x w) i n) ∧
      ∀ w, (Move.adjacent (x w) i n).length = n := by
  induction n generalizing i with
  | zero => exact ⟨Prepared.nil,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨prep,len⟩ := ih (i+1)
    refine ⟨prep.cons (fun w => ⟨i,i+1,1,x w⟩) ?_,fun w => ?_⟩
    · exact (Build.pure (P := fun B => B.Has (fun _ => 1) ∧ B.Has x)
        ⟨Has.lit A _,hx⟩).weaken (Nat.zero_le _)
    · rw [Move.adjacent, List.length_cons, len]

private def Points (A : Mem Ω F) (us : Ω → List F) (n : Nat) :=
  (∀ w, (us w).length = n) ∧ ∀ i, i < n → A.Has (fun w => (us w)[i]?.getD 0)

private theorem Points.split {us : Ω → List F} (h : Points A us (n+1)) :
    ∃ a : Ω → F, ∃ vs : Ω → List F, us = (fun w => a w :: vs w) ∧
      A.Has a ∧ Points A vs n := by
  refine ⟨_, fun w => (us w).tail, ?_, h.2 0 (by omega), ?_, ?_⟩
  · funext w
    have len := h.1 w
    cases he : us w with
    | nil => simp [he] at len
    | cons => simp [he]
  · intro w
    rw [List.length_tail, h.1, Nat.add_sub_cancel]
  · intro i hi
    simp only [List.getElem?_tail]
    exact h.2 (i+1) (Nat.succ_lt_succ hi)

private theorem Points.empty {us : Ω → List F} (h : Points A us 0) :
    us = fun _ => [] := funext fun w => List.eq_nil_of_length_eq_zero (h.1 w)

private def weights (d : Bool) : F → F → F × F :=
  if d then Move.divide else Move.merge

variable (ct : ∀ a : F, a+a=0) (values : List F) (nd : values.Nodup)
    (full : ∀ a, a ∈ values)
include ct nd full

private theorem pair_ready (d : Bool) (i j : Nat) {y : Ω → F}
    (hx : A.Has x) (hy : A.Has y) :
    let m := fun w => Move.mk i j (weights d (x w) (y w)).1 (weights d (x w) (y w)).2
    Build A (1+values.length*2) (fun B =>
      B.Has (fun w => (m w).c) ∧ B.Has (fun w => (m w).d)) := by
  cases d with
  | false =>
    exact (Build.add hx hy).bind fun B _ h =>
      (Build.pure (P := fun C => C.Has (fun w => x w + y w) ∧ C.Has (fun _ => 1))
        ⟨h,Has.lit B 1⟩).weaken (Nat.zero_le _)
  | true =>
    exact (Build.add hx hy).bind fun _ _ h =>
      (Build.unary ct values nd full (fun z => z⁻¹) h).map fun _ _ z => ⟨z,z⟩

private theorem pivot_ready (d : Bool) (i j : Nat) {us : Ω → List F}
    (hx : A.Has x) (ps : Points A us n) :
    Prepared A (1+values.length*2) (fun w => Move.pivot (weights d (x w)) j i (us w)) ∧
      ∀ w, (Move.pivot (weights d (x w)) j i (us w)).length = n := by
  induction n generalizing i us with
  | zero =>
    rw [ps.empty]
    exact ⟨Prepared.nil,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨y,vs,rfl,hy,tail⟩ := ps.split
    obtain ⟨prep,len⟩ := ih (i+1) tail
    refine ⟨prep.cons _ (pair_ready ct values nd full d i j hx hy), fun w => ?_⟩
    rw [Move.pivot]
    exact congrArg Nat.succ (len w)

private theorem prepare (d : Bool) (i : Nat) {us : Ω → List F}
    (ps : Points A us n) (hm : Prepared A (1+values.length*2) ms) :
    Prepared A (1+values.length*2) (fun w => Move.compile d i (us w) (ms w)) := by
  induction n generalizing i us ms with
  | zero =>
    rw [ps.empty]
    exact hm
  | succ n ih =>
    obtain ⟨a,vs,rfl,ha,tail⟩ := ps.split
    obtain ⟨ne,nlen⟩ := near (cost := 1+values.length*2) ha i n
    obtain ⟨pv,plen⟩ := pivot_ready ct values nd full d (i+1) i ha tail
    cases d with
    | true =>
      simp only [Move.compile, ↓reduceIte, tail.1]
      exact pv.append (ih (i+1) tail (ne.append hm nlen)) plen
    | false =>
      simp only [Move.compile, Bool.false_eq_true, ↓reduceIte, tail.1]
      exact (ne.reverse nlen).append (ih (i+1) tail (pv.append hm plen))
        (fun w => by rw [List.length_reverse,nlen])

/-- The row readiness condition for one direction follows from point registers. -/
theorem prepareRows (d : Bool) {us : Ω → List F}
    (len : ∀ w, (us w).length = n)
    (points : ∀ i, i < n → A.Has (fun w => (us w)[i]?.getD 0)) :
    Build A (n^2 * (1+values.length*2)) (fun B => ∀ r, r < n^2 →
      B.Has (fun w => (rowAt (Move.compile d 0 (us w) []) r).c) ∧
      B.Has (fun w => (rowAt (Move.compile d 0 (us w) []) r).d)) := by
  have h := prepare ct values nd full d 0 (us := us) (A := A) (n := n)
    ⟨len,points⟩ Prepared.nil
  have b := Build.batch (List.range (n^2)) (1+values.length*2)
    (fun r (B : Mem Ω F) =>
      B.Has (fun w => (rowAt (Move.compile d 0 (us w) []) r).c) ∧
      B.Has (fun w => (rowAt (Move.compile d 0 (us w) []) r).d))
    (fun _ {_ _} e p => ⟨p.1.mono e, p.2.mono e⟩) (fun r _ => h r)
  simpa only [List.length_range, List.mem_range] using b

theorem Stored.compilePoints {t : Nat} {us : Ω → List F}
    {z : Ω → (tower ct t).carrier} (hz : Stored ct t A z) (d : Bool)
    (len : ∀ w, (us w).length = t)
    (points : ∀ i, i < t → A.Has (fun w => (us w)[i]?.getD 0)) :
    Build A (t^2 * (1+values.length*2) + t^2 * (4*2^t)) (fun B => Stored ct t B
      (fun w => Move.apply (tower ct t).free (Move.compile d 0 (us w) []) (z w))) :=
  (prepareRows ct values nd full d len points).bind fun _ e ready =>
    (hz.mono e).compile d len ready

end DualColoring.RAM
