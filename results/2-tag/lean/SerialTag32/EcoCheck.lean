import SerialTag32.EcoEdit

/-! Tie a real sequence of byte exchanges to one unresized edit.
The final CHECK is left pending, including in the halt case. -/
namespace SerialTag32.Eco
open Source Stacks Sorting ByteMachine
variable {m C : Nat}

structure Packed (C : Nat) (v : Slots) (xs : Rows) : Prop where
  len : xs.length+1 = C
  loadEq : load xs = live v
  count : weight xs = C/4-1

structure Checked (C : Nat) (v : Slots) (xs : Rows) : Prop extends Packed C v xs where
  sorted : fuel xs = 0
  buf : Wide.Buffer (4*C) (stop ++ data xs)

theorem check (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (a : Packed C v xs) (h : Wide.Buffer (4*C) (stream xs)) :
    ∃ ys, Checked C v ys ∧
      Path p (bank (4*C) t (i,.sort) (stream xs))
        (bank (4*C) t (i,inspect ys) (stop ++ data ys)) := by
  have ne : xs ≠ [] := by
    intro e;have b := a.loadEq;rw [e] at b;simp [load,codes,contents,live] at b
  obtain ⟨ys,l,u,w,f,b,r⟩ := normalize p i t xs h ne
  exact ⟨ys,⟨⟨by rw [l,a.len],u.trans a.loadEq,w.trans a.count⟩,f,b⟩,r⟩

theorem packed_rows (v : Slots) (e : v.length+2 = C) : Packed C v (rows C v) := by
  have l : (book v).length = v.length+1 := by simp [book]
  have r : codes (rows C v) = book v := paint_codes _ _
  constructor
  · have a := congrArg List.length r
    rw [l,codes,List.length_map] at a;omega
  · rw [load,r]
    clear e r l
    induction v with
    | nil => rfl
    | cons x v ih =>
      rcases x with _ | ⟨s,b⟩
      · exact ih
      · exact congrArg (_ :: ·) ih
  · rw [weight,rows,paint_marks,l,Nat.min_eq_left (by omega)]
    have a (n k : Nat) :
        (contents (List.replicate n (none : Option Unit) ++ List.replicate k (some ()))).length = k := by
      induction n with
      | zero =>
        simp only [List.replicate_zero,List.nil_append]
        induction k <;> simp [contents,List.replicate_succ, *]
      | succ n ih => rw [List.replicate_succ,List.cons_append,contents,ih]
    exact a _ _

theorem execute (p : Program (m+1)) (f : Frame (Fin (m+1))) (t : Bool)
    (wf : well f) (h : Wide.Buffer (4*f.cap) (stream (rows f.cap f.slots))) :
    let out := runEdit f.pc (p f.pc) f.slots
    ∃ xs k, Checked f.cap out.2 xs ∧ 0 < k ∧
      Trace (machine p) k (bank (4*f.cap) t (f.pc,.exec none false) (stream (rows f.cap f.slots)))
        (bank (4*f.cap) t (out.1,inspect xs) (stop ++ data xs)) := by
  obtain ⟨xs,e⟩ := first wf
  rw [e] at h ⊢
  let o := runEdit f.pc (p f.pc) (none::xs)
  have l : o.2.length+2 = f.cap := by
    have b := wf.2.1;rw [e] at b
    unfold o runEdit
    cases p f.pc with
    | pop s => rw [edit];dsimp;rw [(pop_correct s (none::xs)).2.2.2,b]
    | _ => exact b
  obtain ⟨a,n,tr⟩ := (execPass p f.pc f.cap xs none).all t h
  obtain ⟨b,st⟩ := transfer p (o.1,.turn) stop (data (rows f.cap o.2)) a stop_ok stop_ok
    false (o.1,.sort) rfl t
  obtain ⟨ys,c,k,z⟩ := check p o.1 t (packed_rows o.2 l) b
  exact ⟨ys,n+(k+1),c,by omega,append_trace tr (.more st z)⟩

theorem checkSize {v : Slots} {xs : Rows} (h : Checked C v xs) :
    (vacancy xs = false ↔ (contents v).length+2 = C) ∧
    (unmarked xs = false ↔ (contents v).length+2 ≤ C/4) := by
  rw [vacancy_iff,unmarked_iff _ h.sorted,h.loadEq,h.count,live,List.length_append,
    List.length_map,List.length_singleton]
  have := h.len
  omega

end SerialTag32.Eco
