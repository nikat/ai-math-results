import SerialTag32.EcoPairs

/-! Actual change of both physical banks at the full threshold. -/
namespace SerialTag32.Eco
open ByteMachine Source Growth
variable {m n C : Nat}

theorem enlarged {xs : Rows} (h : Wide.Buffer n (stream xs)) :
    let u := growA (Fifo.a n (stream xs))
    let w := growB (Fifo.b n (stream xs))
    let z := Memory.stream u w
    Wide.Buffer (2*n) z ∧ Paired z xs ∧ u = Fifo.a (2*n) z ∧ w = Fifo.b (2*n) z := by
  obtain ⟨la,lb,eq⟩ := Wide.sizes h
  let u := growA (Fifo.a n (stream xs))
  let w := growB (Fifo.b n (stream xs))
  have a : u.length = 2*n := by
    unfold u growA
    rw [Ring.weave_length _ _ (lag_length _ _),lag_length,la]
  have b : w.length = 2*n := by
    unfold w growB
    rw [Ring.weave_length _ _ (Shrink.blank_length _),Shrink.blank_length,lb]
  have l : (Memory.stream u w).length = 2*(2*n) := by simp [Memory.stream,a,b];omega
  have ho : odds (Memory.stream u w) = stream xs := (recovery _ _).trans eq
  have r := recovered ho (by rw [h.len,l])
  obtain ⟨j,hj⟩ := h.size
  obtain ⟨i,hi⟩ := h.multiple
  exact ⟨⟨⟨j+1,by rw [hj,Nat.pow_succ,Nat.mul_comm]⟩,⟨2*i+1,by omega⟩,
    l,r.safe⟩,r,Fifo.inverse _ _ _ _ a b rfl⟩

theorem growEdge (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {xs : Rows} (h : Wide.Buffer n (stop ++ data xs)) (f : vacancy xs = false) :
    ∃ z, Wide.Buffer (2*n) z ∧ Paired z xs ∧
      Edge (machine p) (bank n t (i,inspect xs) (stop ++ data xs)) false
        (bank (2*n) (!t) (i,.gi none false) z) := by
  have hr : Wide.Byte ((machine p).send (reg i (inspect xs))) := by rw [sends];exact stop_ok
  obtain ⟨post,calls⟩ := Wide.exchange (machine p) _ _ _ h stop_ok hr
  rw [sends] at post
  obtain ⟨sz,r,ea,eb⟩ := enlarged (xs:=xs) post
  have mode : (machine p).react (reg i (inspect xs)) stop =
      ⟨.grow,false,reg i (.gi none false)⟩ := by
    simp [reacts,inspect,tick,decideSize,f,action]
  refine ⟨_,sz,r,hr.1,len i (.gi none false),stop,_,_,calls,?_⟩
  simp only [bank,Fifo.config,mode,Wide.reset false _ _ hr stop_ok,Bool.xor_false]
  refine ⟨?_,trivial,trivial,by cases t <;> rfl,rfl⟩
  rw [← ea,← eb]
  obtain ⟨q,e⟩ := Wide.split post
  have a := (Wide.sizes post).1
  change Fifo.a n (stream xs) = _ at e
  change (Fifo.a n (stream xs)).length = n at a
  rw [sends,show outgoing (inspect xs) = stop by rfl,← stream]
  rw [e] at a ⊢
  exact ByteMachine.grow _ _ _ (by unfold Ring.Size;rw [a];exact post.size)

theorem growRead (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {xs : Rows} {z : Bits} (h : Wide.Buffer n z) (a : Paired z xs) :
    Wide.Buffer n (stream (grown xs)) ∧
    Path p (bank n t (i,.gi none false) z) (bank n t (i,.sort) (stream (grown xs))) := by
  obtain ⟨b,r⟩ := (a.read p i none false).all t h
  obtain ⟨c,s⟩ := transfer p (i,.gt) stop (byte (hole false) ++ data (double xs))
    b stop_ok (byte_ok (hole true)) false (i,.gf) rfl t
  change Wide.Buffer n ((byte (hole false) ++ data (double xs)) ++ byte (hole true)) at c
  rw [List.append_assoc] at c
  obtain ⟨d,u⟩ := transfer p (i,.gf) (byte (hole false)) _ c (byte_ok _) stop_ok
    false (i,.sort) rfl t
  simp only [grown,stream,data_append,data_cons,data_nil,List.append_nil]
  change Edge _ _ _ (bank n t (i,.gf) ((byte (hole false) ++ data (double xs)) ++ byte (hole true))) at s
  rw [List.append_assoc] at s
  exact ⟨d,(r.trans (.one s)).trans (.one u)⟩

theorem grown_effect (xs : Rows) :
    (grown xs).length = 2*xs.length+1 ∧ load (grown xs) = load xs ∧
      weight (grown xs) = 2*weight xs+1 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change (x::hole x.2::grown xs).length = _ ∧ load (x::hole x.2::grown xs) = _ ∧
      weight (x::hole x.2::grown xs) = _
    obtain ⟨a,f⟩ := x
    cases a <;> cases f <;> simp [weight,load,hole,codes,marks,mark,Sorting.contents] at ih ⊢ <;>
      exact ⟨by omega,ih.2.1,by omega⟩

theorem grow (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (h : Checked C v xs) (f : vacancy xs = false)
    (div : ∃ j, C = 4*(j+1)) :
    ∃ ys, Checked (2*C) v ys ∧ Path p
      (bank (4*C) t (i,inspect xs) (stop ++ data xs))
      (bank (4*(2*C)) (!t) (i,inspect ys) (stop ++ data ys)) := by
  obtain ⟨z,a,b,s⟩ := growEdge p i t h.buf f
  obtain ⟨d,r⟩ := growRead p i (!t) a b
  rw [show 2*(4*C)=4*(2*C) by omega] at r s d
  obtain ⟨l,e,w⟩ := grown_effect xs
  obtain ⟨j,hj⟩ := div
  have pk : Packed (2*C) v (grown xs) :=
    ⟨by have := h.len;omega,e.trans h.loadEq,by have := h.count;omega⟩
  obtain ⟨ys,c,q⟩ := check p i (!t) pk d
  exact ⟨ys,c,((Path.one s).trans r).trans q⟩

end SerialTag32.Eco
