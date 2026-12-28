import SerialTag32.Compiler

/-! Unbounded ordinary FIFO semantics. Every odd bit of the laid-out
stream is zero. This suffices to keep the split A bit zero at each
idle size command, without assumptions on t or k. -/
namespace SerialTag32
namespace Fifo
open ByteMachine Memory

def Clear (xs : Bits) : Prop := ∀ j, 2*j+1 < xs.length → xs[2*j+1]? = some false

theorem join {u v : Bits} (hu : Clear u) (hv : Clear v) (even : ∃ l, u.length = 2*l) :
    Clear (u ++ v) := by
  intro j h
  rw [List.length_append] at h
  by_cases e : 2*j+1 < u.length
  · rw [List.getElem?_append_left e]; exact hu _ e
  obtain ⟨l,hl⟩ := even
  rw [List.getElem?_append_right (by omega),show 2*j+1-u.length = 2*(j-l)+1 by omega]
  exact hv _ (by omega)

theorem after {u v : Bits} (h : Clear (u ++ v)) (even : ∃ l, u.length = 2*l) :
    Clear v := by
  obtain ⟨l,e⟩ := even
  intro j hj
  have a := h (l+j) (by rw [List.length_append];omega)
  rw [List.getElem?_append_right (by omega),show 2*(l+j)+1-u.length=2*j+1 by omega] at a
  exact a

theorem byte (m x y z : Bool) : Clear (Codec.byte m x y z) := by
  intro i h
  change 2*i+1 < 8 at h
  have l : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases l with rfl | rfl | rfl | rfl <;> rfl

theorem layout (C : Nat) (xs : Source.Slots) : Clear (Codec.layout C xs) := by
  induction xs with
  | nil => exact join (byte _ _ _ _) (byte _ _ _ _) ⟨4,rfl⟩
  | cons x xs ih =>
    rw [Codec.layout]
    rcases x with _ | ⟨s,b⟩ <;> exact join (byte _ _ _ _) ih ⟨4,rfl⟩

structure Buffer (n : Nat) (v : Bits) : Prop where
  size : ∃ j : Nat, n = 2^j
  even : ∃ i : Nat, n = 2*(i+1)
  len : v.length = 2*n
  clear : Clear v

def a (n : Nat) (v : Bits) := List.zipWith (· ^^ ·) (v.take n) (v.drop n)
def b (n : Nat) (v : Bits) := v.drop n
def config (n : Nat) (s v : Bits) (t k : Bool) : Config := ⟨s,t,k,a n v,b n v⟩

theorem sizes {n : Nat} {v : Bits} (h : Buffer n v) :
    (a n v).length = n ∧ (b n v).length = n ∧ stream (a n v) (b n v) = v := by
  have z : (v.take n).length = n := by rw [List.length_take,h.len];omega
  have y : (v.drop n).length = n := by rw [List.length_drop,h.len];omega
  refine ⟨by rw [a,List.length_zipWith,z,y,Nat.min_self],y,?_⟩
  rw [stream,a,b,Codec.cancel _ _ (z.trans y.symm),List.take_append_drop]

theorem inverse (n : Nat) (v u w : Bits) (hu : u.length = n) (hw : w.length = n)
    (h : stream u w = v) : u = a n v ∧ w = b n v := by
  have e : (List.zipWith (· ^^ ·) u w).length = n := by
    rw [List.length_zipWith,hu,hw,Nat.min_self]
  subst v
  unfold a b stream
  rw [← e,List.take_left,List.drop_left,Codec.cancel u w (hu.trans hw.symm)]
  exact ⟨rfl,rfl⟩

theorem split {n : Nat} {v : Bits} (h : Buffer n v) : ∃ u, a n v = u ++ [false] := by
  obtain ⟨i,e⟩ := h.even
  have x := h.clear i (by rw [h.len];omega)
  have y := h.clear (2*i+1) (by rw [h.len];omega)
  apply List.getLast?_eq_some_iff.mp
  rw [List.getLast?_eq_getElem?,(sizes h).1,a,List.getElem?_zipWith,
    List.getElem?_take,List.getElem?_drop,ite_eq_left (by omega),
    show n-1 = 2*i+1 by omega,show n+(2*i+1)=2*(2*i+1)+1 by omega,x,y]
  rfl

/-- A controller tick over an ordinary padded stream, regardless of
its capacity. The flag bits in the conclusion need not be specified. -/
theorem step {n : Nat} (M : Machine) (s d tail : Bits) (h : Buffer n (d ++ tail))
    (old : d.length = 8) (new : (M.send s).length = 8) (clear : Clear (M.send s))
    (mode : (M.react s d).mode = .idle) (len : (M.react s d).state.length = M.width)
    (t k : Bool) :
    Buffer n (tail ++ M.send s) ∧
    ∃ t' k', Edge M (config n s (d ++ tail) t k) (M.react s d).report
      (config n (M.react s d).state (tail ++ M.send s) t' k') := by
  have post : Buffer n (tail ++ M.send s) := by
    have l := h.len
    rw [List.length_append] at l
    refine ⟨h.size,h.even,by rw [List.length_append];omega,?_⟩
    exact join (after h.clear ⟨4,old⟩) clear ⟨n-4,by omega⟩
  obtain ⟨la,lb,re⟩ := sizes h
  have sz : Ring.Size (a n (d ++ tail)) := by unfold Ring.Size;rw [la];exact h.size
  obtain ⟨u,w,calls,endEq,lu,lw⟩ := BytePort.fifo (M.send s) d tail _ _ re
    (old.trans new.symm) (la.trans lb.symm) sz
  obtain ⟨rfl,rfl⟩ := inverse n _ _ _ (lu.trans la) (lw.trans lb) endEq
  let k' := sync k (M.send s) d
  let t' := t ^^ (k ^^ k')
  refine ⟨post,t',k',new,len,d,_,_,calls,?_⟩
  change Change (M.react s d).mode t' k' _ _ _ _ ∧ _ ∧ _ ∧
    Capacity.nextT (M.react s d).mode t' = t' ∧ nextK (M.react s d).mode k' = k'
  rw [mode]
  refine ⟨?_,rfl,rfl,by cases t' <;> rfl,by cases k' <;> rfl⟩
  obtain ⟨p,e⟩ := split post
  simp only [config,e]
  exact ByteMachine.idle _ _ _ _

end Fifo
end SerialTag32
