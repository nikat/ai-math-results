import SerialTag32.Fifo

/-! Ordinary exchange needs the last bit of each byte clear. This
weaker alignment invariant also holds immediately after doubling. -/
namespace SerialTag32
namespace Wide
open ByteMachine Memory

def Safe (v : Bits) := ∀ j, 8*j+7 < v.length → v[8*j+7]? = some false

structure Buffer (n : Nat) (v : Bits) : Prop where
  size : ∃ j : Nat, n = 2^j
  multiple : ∃ i : Nat, n = 8*(i+1)
  len : v.length = 2*n
  safe : Safe v

def Byte (d : Bits) := d.length = 8 ∧ d[7]? = some false

theorem roll {n : Nat} {d v r : Bits} (h : Buffer n (d ++ v)) (hd : d.length = 8)
    (hr : Byte r) : Buffer n (v ++ r) := by
  obtain ⟨a,b,l,c⟩ := h
  have len := hr.1
  rw [List.length_append,hd] at l
  refine ⟨a,b,by rw [List.length_append];omega,?_⟩
  intro j hj
  rw [List.length_append] at hj
  by_cases p : 8*j+7 < v.length
  · have z := c (j+1) (by rw [List.length_append];omega)
    rw [List.getElem?_append_right (by omega),show 8*(j+1)+7-d.length=8*j+7 by omega] at z
    rw [List.getElem?_append_left p];exact z
  · obtain ⟨i,hi⟩ := b
    rw [List.getElem?_append_right (by omega),show 8*j+7-v.length=7 by omega]
    exact hr.2

theorem sizes {n : Nat} {v : Bits} (h : Buffer n v) :
    (Fifo.a n v).length = n ∧ (Fifo.b n v).length = n ∧
    stream (Fifo.a n v) (Fifo.b n v) = v := by
  have x : (v.take n).length = n := by rw [List.length_take,h.len];omega
  have y : (v.drop n).length = n := by rw [List.length_drop,h.len];omega
  refine ⟨by rw [Fifo.a,List.length_zipWith,x,y,Nat.min_self],y,?_⟩
  rw [stream,Fifo.a,Fifo.b,Codec.cancel _ _ (x.trans y.symm),List.take_append_drop]

theorem split {n : Nat} {v : Bits} (h : Buffer n v) : ∃ u, Fifo.a n v = u ++ [false] := by
  obtain ⟨i,e⟩ := h.multiple
  have x := h.safe i (by rw [h.len];omega)
  have y := h.safe (2*i+1) (by rw [h.len];omega)
  apply List.getLast?_eq_some_iff.mp
  rw [List.getLast?_eq_getElem?,(sizes h).1,Fifo.a,List.getElem?_zipWith,
    List.getElem?_take,List.getElem?_drop,ite_eq_left (by omega),
    show n-1=8*i+7 by omega,show n+(8*i+7)=8*(2*i+1)+7 by omega,x,y]
  rfl

theorem reset (k : Bool) (r d : Bits) (hr : Byte r) (hd : Byte d) : sync k r d = false := by
  have aux (m : Nat) (k : Bool) (r d : Bits) (lr : r.length = m+1)
      (ld : d.length = m+1) (ar : r[m]? = some false) (ad : d[m]? = some false) :
      sync k r d = false := by
    induction m generalizing r d k with
    | zero =>
      match r,d with
      | a::rs,b::ds =>
        simp at lr ld ar ad;subst rs ds a b;rfl
      | [],_ => contradiction
      | _,[] => contradiction
    | succ m ih =>
      cases r with
      | nil => contradiction
      | cons a r =>
        cases d with
        | nil => contradiction
        | cons b d => exact ih _ r d (Nat.succ.inj lr) (Nat.succ.inj ld) ar ad
  exact aux 7 k r d hr.1 hd.1 hr.2 hd.2

theorem exchange {n : Nat} (M : Machine) (s d v : Bits) (h : Buffer n (d ++ v))
    (hd : Byte d) (hr : Byte (M.send s)) :
    Buffer n (v ++ M.send s) ∧
    Shrink.Calls (Fifo.a n (d ++ v)) (Fifo.b n (d ++ v)) (M.send s) d
      (Fifo.a n (v ++ M.send s)) (Fifo.b n (v ++ M.send s)) := by
  obtain ⟨la,lb,e⟩ := sizes h
  have sz : Ring.Size (Fifo.a n (d ++ v)) := by unfold Ring.Size;rw [la];exact h.size
  obtain ⟨u,w,calls,out,lu,lw⟩ := BytePort.fifo (M.send s) d v _ _ e
    (hd.1.trans hr.1.symm) (la.trans lb.symm) sz
  obtain ⟨rfl,rfl⟩ := Fifo.inverse n _ _ _ (lu.trans la) (lw.trans lb) out
  exact ⟨roll h hd.1 hr,calls⟩

theorem idle {n : Nat} (M : Machine) (s d v : Bits) (h : Buffer n (d ++ v))
    (hd : Byte d) (hr : Byte (M.send s)) (s' : Bits) (flag : Bool)
    (mode : M.react s d = ⟨.idle,flag,s'⟩) (len : s'.length = M.width) (t : Bool) :
    Buffer n (v ++ M.send s) ∧
    Edge M (Fifo.config n s (d ++ v) t false) flag
      (Fifo.config n s' (v ++ M.send s) t false) := by
  obtain ⟨post,calls⟩ := exchange M s d v h hd hr
  refine ⟨post,hr.1,len,d,_,_,calls,?_⟩
  simp only [Fifo.config,mode,reset false _ _ hr hd,Bool.xor_false]
  refine ⟨?_,trivial,trivial,by cases t <;> rfl,rfl⟩
  obtain ⟨p,e⟩ := split post
  rw [e]
  exact ByteMachine.idle _ _ _ _

end Wide
end SerialTag32
