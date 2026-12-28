import DualColoring.MoveShape
import DualColoring.UpdateRAM

/-!
# Arithmetic RAM execution of the two changes of basis

The row schedule depends on the rank and direction alone. Scalar operands
may depend on the input. Given their registers, a row of the schedule uses
two scalar multiplications and two additions per mask. Both shifts of the
same derivative slice are register selections.
-/
namespace DualColoring.RAM
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring Square

variable {Ω F : Type} [Field F] {ct : ∀ a : F, a+a=0} {t i j : Nat}
    {A : Mem Ω F} {x : Ω → (tower ct t).carrier}

def rowAt (ms : List (Move F)) (r : Nat) : Move F :=
  ms[r]?.getD ⟨0,0,0,0⟩

private theorem row_update (ct : ∀ a : F, a+a=0) (t : Nat)
    (m : Move F) (hi : m.i < t) (z : (tower ct t).carrier) :
    (Move.extend (tower ct t).free m).run z =
      part ct t m.i false z +
        (gen (tower ct t).model m.i *
            ((tower ct t).model.emb m.c * part ct t m.i true z) +
          gen (tower ct t).model m.j *
            ((tower ct t).model.emb m.d * part ct t m.i true z)) := by
  have h : m.i < (tower ct t).model.e.length := by rw [(tower ct t).rank]; exact hi
  rw [single_update ct t m.i (Move.extend (tower ct t).free m).isEndo
      (Move.extend_miss _ m), Move.extend_hit _ m h]
  grind

theorem Stored.row (hx : Stored ct t A x) (m : Ω → Move F)
    (hi : i < t) (hj : j < t) (mi : ∀ w, (m w).i = i) (mj : ∀ w, (m w).j = j)
    (hc : A.Has (fun w => (m w).c)) (hd : A.Has (fun w => (m w).d)) :
    Build A (4 * 2^t) (fun B => Stored ct t B
      (fun w => (Move.extend (tower ct t).free (m w)).run (x w))) := by
  have bound (w : Ω) : (m w).i < t := by rw [mi]; exact hi
  simp only [row_update ct t _ (bound _), mi, mj]
  rw [show (4:Nat) * 2^t = 2^t + (2^t + (2^t + 2^t)) by omega]
  refine ((hx.slice hi true).scale hc).bind fun _ e p => ?_
  refine (((hx.slice hi true).mono e).scale (hd.mono e)).bind fun _ f q => ?_
  refine (((p.mono f).shift hi).add (q.shift hj)).bind fun _ g y => ?_
  exact ((((hx.slice hi false).mono e).mono f).mono g).add y

private theorem split_row {m : Move F} {l ms : List (Move F)}
    (h : ms.map (fun a => (a.i,a.j)) = (m::l).map (fun a => (a.i,a.j))) :
    ms = rowAt ms 0 :: ms.tail ∧ (rowAt ms 0).i = m.i ∧ (rowAt ms 0).j = m.j ∧
      ms.tail.map (fun a => (a.i,a.j)) = l.map (fun a => (a.i,a.j)) := by
  cases ms with
  | nil => simp at h
  | cons n ms =>
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.1.1, h.1.2, h.2⟩

theorem Stored.rows (hx : Stored ct t A x)
    (l : List (Move F)) (ms : Ω → List (Move F))
    (shape : ∀ w, (ms w).map (fun a => (a.i,a.j)) = l.map (fun a => (a.i,a.j)))
    (bounds : ∀ m ∈ l, m.i < t ∧ m.j < t)
    (ready : ∀ r, r < l.length → A.Has (fun w => (rowAt (ms w) r).c) ∧
      A.Has (fun w => (rowAt (ms w) r).d)) :
    Build A (l.length * (4 * 2^t)) (fun B => Stored ct t B
      (fun w => Move.apply (tower ct t).free (ms w) (x w))) := by
  induction l generalizing ms with
  | nil =>
    have he (w : Ω) : ms w = [] := by simpa using shape w
    simp only [List.length_nil, Nat.zero_mul, he]
    exact Build.pure hx
  | cons m l ih =>
    have s (w : Ω) := split_row (shape w)
    have tailReady (r : Nat) (hr : r < l.length) :
        A.Has (fun w => (rowAt (ms w).tail r).c) ∧
        A.Has (fun w => (rowAt (ms w).tail r).d) := by
      simp only [rowAt, List.getElem?_tail]
      exact ready (r+1) (Nat.succ_lt_succ hr)
    have eq (w : Ω) :
        Move.apply (tower ct t).free (ms w) (x w) =
        (Move.extend (tower ct t).free (rowAt (ms w) 0)).run
          (Move.apply (tower ct t).free (ms w).tail (x w)) := by
      conv => lhs; rw [(s w).1]
      rfl
    simp only [eq]
    rw [List.length_cons, Nat.succ_mul]
    refine (ih (fun w => (ms w).tail) (fun w => (s w).2.2.2)
      (fun n hn => bounds n (List.mem_cons_of_mem _ hn)) tailReady).bind fun _ e hy => ?_
    obtain ⟨hi,hj⟩ := bounds m List.mem_cons_self
    obtain ⟨hc,hd⟩ := ready 0 (by simp)
    exact hy.row (fun w => rowAt (ms w) 0) hi hj
      (fun w => (s w).2.1) (fun w => (s w).2.2.1) (hc.mono e) (hd.mono e)

theorem Stored.compile {us : Ω → List F} (hx : Stored ct t A x)
    (d : Bool) (len : ∀ w, (us w).length = t)
    (ready : ∀ r, r < t^2 →
      A.Has (fun w => (rowAt (Move.compile d 0 (us w) []) r).c) ∧
      A.Has (fun w => (rowAt (Move.compile d 0 (us w) []) r).d)) :
    Build A (t^2 * (4 * 2^t)) (fun B => Stored ct t B
      (fun w => Move.apply (tower ct t).free (Move.compile d 0 (us w) []) (x w))) := by
  let vs := List.replicate t (0 : F)
  have size : vs.length = t := List.length_replicate
  have count : (Move.compile d 0 vs []).length ≤ t^2 := by
    rw [Move.compile_length, size, List.length_nil, Nat.add_zero, Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have bounds (m : Move F) (hm : m ∈ Move.compile d 0 vs []) : m.i < t ∧ m.j < t := by
    rw [← size]
    cases d
    · exact Move.bwd_bounds vs m hm
    · exact Move.fwd_bounds vs m hm
  exact (hx.rows (Move.compile d 0 vs []) (fun w => Move.compile d 0 (us w) [])
    (fun w => Move.compile_shape d 0 ((len w).trans size.symm))
    bounds (fun r hr => ready r (Nat.lt_of_lt_of_le hr count))).weaken
      (Nat.mul_le_mul_right _ count)

end DualColoring.RAM
