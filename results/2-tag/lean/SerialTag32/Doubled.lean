import SerialTag32.WideCode

/-! An ordinary exchange followed by physical growth gives another
readable configuration. The returned front flag is tracked exactly. -/
namespace SerialTag32
namespace Wide
open ByteMachine Memory Growth

theorem twice {n : Nat} {v : Bits} {xs : Source.Slots}
    (h : Buffer n v) (e : v = encodeSlots xs) :
    let u := growA (Fifo.a n v)
    let w := growB (Fifo.b n v)
    let z := stream u w
    Buffer (2*n) z ∧ Reads z (thin xs) ∧ u = Fifo.a (2*n) z ∧ w = Fifo.b (2*n) z := by
  obtain ⟨la,lb,eq⟩ := sizes h
  let u := growA (Fifo.a n v)
  let w := growB (Fifo.b n v)
  have a : u.length = 2*n := by
    unfold u growA
    rw [Ring.weave_length _ _ (lag_length _ _),lag_length,la]
  have b : w.length = 2*n := by
    unfold w growB
    rw [Ring.weave_length _ _ (Shrink.blank_length _),Shrink.blank_length,lb]
  have l : (stream u w).length = 2*(2*n) := by simp [stream,a,b];omega
  have ho : odds (stream u w) = encodeSlots xs := (recovery _ _).trans (eq.trans e)
  have r := recover ho (by rw [← e,h.len,l])
  obtain ⟨j,hj⟩ := h.size
  obtain ⟨i,hi⟩ := h.multiple
  exact ⟨⟨⟨j+1,by rw [hj,Nat.pow_succ,Nat.mul_comm]⟩,⟨2*i+1,by omega⟩,
    l,safe_read r⟩,r,Fifo.inverse _ _ _ _ a b rfl⟩

theorem expand {n : Nat} (M : Machine) (s d v : Bits) (h : Buffer n (d ++ v))
    (hd : Byte d) (hr : Byte (M.send s)) (s' : Bits)
    (mode : M.react s d = ⟨.grow,false,s'⟩) (len : s'.length = M.width) (t : Bool)
    (xs : Source.Slots) (eq : v ++ M.send s = encodeSlots xs) :
    ∃ z, Buffer (2*n) z ∧ Reads z (thin xs) ∧
      Edge M (Fifo.config n s (d ++ v) t false) false
        (Fifo.config (2*n) s' z (!t) false) := by
  obtain ⟨post,calls⟩ := exchange M s d v h hd hr
  obtain ⟨sz,r,ea,eb⟩ := twice post eq
  refine ⟨_,sz,r,hr.1,len,d,_,_,calls,?_⟩
  simp only [Fifo.config,mode,reset false _ _ hr hd,Bool.xor_false]
  refine ⟨?_,trivial,trivial,by cases t <;> rfl,rfl⟩
  rw [← ea,← eb]
  obtain ⟨p,e⟩ := split post
  have a := (sizes post).1
  rw [e] at a ⊢
  exact ByteMachine.grow _ _ _ (by unfold Ring.Size;rw [a];exact post.size)

end Wide
end SerialTag32
