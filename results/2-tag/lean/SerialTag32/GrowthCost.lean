import SerialTag32.InputLength

/-! A regression test for the distinction between universality and
live space. The growing-only compiler has unbounded physical words even
on one unconditional jump and empty stacks. -/
namespace SerialTag32
namespace Space
open ByteMachine

theorem raw_size (v : List Cell) : 2*v.length ≤ (body v).length := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons c v ih =>
    cases c with
    | clock b => cases b <;> simp [body] <;> omega
    | data b => simp [body];omega

theorem at_least (r : Loop.Routine) (k i : Nat) {bs : Banks} (v : Packet.Valid bs) :
    2*dataSize bs ≤ (Loop.At r k i bs).length := by
  unfold Loop.At Packet.boundary Packet.atBit station State.raw
  simp only [work,Bool.false_eq_true,↓reduceIte,List.length_cons]
  have e := raw_size (mount (Packet.wave k (Loop.plan r)) (Packet.width*i+0)
    (2^(23+k)) bs).cells
  rw [cells _ _ _ _ (Packet.fitsClock k v)] at e
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))
    (Nat.le_trans e (Nat.le_add_right _ 2))

theorem payload {M : Machine} {b : Config} {bs : Banks} (rep : Rep M b bs) :
    b.u.length + b.w.length ≤ dataSize bs := by
  obtain ⟨v,_,rfl⟩ := rep
  simp only [Assembly.closed,frontOf,Memory.mem,Memory.front,Raw.put,Control.pack,
    Control.flip,Control.registers,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    dataSize,toggled,List.length_map,List.length_cons,List.length_nil,List.length_take,
    List.length_drop,Ring.encode_length,Bool.false_eq_true,↓reduceIte]
  omega

end Space
namespace Wide
open Source ByteMachine Loop Refinement
variable {m : Nat} {p : Program m}

theorem after_steps (f : Nat → Source.State (Fin m))
    (go : ∀ j, Source.step p (f j) = some (f (j+1))) (j : Nat) :
    let r := routine (device p)
    let start := banks p (f 0)
    let n := 2^j * (8 * count (f 0))
    ∃ i v xs t, j ≤ i ∧ QuietFor r start i ∧
      Buffer n v ∧ Reads v xs ∧ view (f j).pc xs = f j ∧
      Rep (device p) (Fifo.config n (entry p (f j).pc) v t false) (seeds r start i) := by
  induction j with
  | zero =>
    obtain ⟨h,r⟩ := init_ready (f 0)
    simp only [Nat.pow_zero,Nat.one_mul]
    exact ⟨0,_,_,false,Nat.le_refl _,by intro i hi;omega,h,r,init_view _,
      represents _ (startConfig p (f 0)) (entry_len p _)⟩
  | succ j ih =>
    obtain ⟨i,v,xs,t,l,q,h,r,e,rep⟩ := ih
    have sem := semantics p (f j).pc xs
    rw [e,go j] at sem
    cases a : (execute p (f j).pc xs).2 with
    | none => rw [a] at sem;contradiction
    | some z =>
      rw [a,Option.map_some,Option.some.injEq] at sem
      have pc : (f (j+1)).pc = z := by rw [← sem];rfl
      obtain ⟨y,hy,ry,tr⟩ := continue_step p _ _ _ _ h r t a
      obtain ⟨ok,g⟩ := ByteMachine.trace tr rep
      dsimp only
      rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc 2 (2^j)]
      refine ⟨i+(xs.length+2),y,_,!t,by omega,chain q ok,hy,ry,?_,?_⟩
      · rw [pc,view_thin,sem]
      · rw [pc,combine];exact g

theorem physical_growth (s : Source.State (Fin m)) (h : Infinite p s) (j : Nat) :
    ∃ t, j < t ∧ 4*(2^j*(8*count s)) ≤ (run t (encode p s)).length := by
  obtain ⟨f,rfl,go⟩ := h
  obtain ⟨i,v,xs,t,lo,q,b,_,_,rep⟩ := after_steps f go j
  obtain ⟨validity,z,hz,pre⟩ := Loop.before _ _ (length_ok (device p))
    (valid _ (startConfig p (f 0))) i q
  have size := Space.payload rep
  dsimp only [Fifo.config] at size
  rw [(sizes b).1,(sizes b).2.1] at size
  refine ⟨z,by omega,?_⟩
  unfold encode ByteMachine.encode
  rw [pre.finish]
  refine Nat.le_trans ?_ (Space.at_least _ _ _ validity)
  unfold banks at size
  omega

def spin : Program 1 := fun _ => .jump 0

theorem empty_loop (j : Nat) :
    ∃ t, j < t ∧ 128 * 2^j ≤ (run t (input spin [] [])).length := by
  let s := Source.start [] [] 0
  have h : Infinite spin s := ⟨fun _ => s,rfl,fun _ => rfl⟩
  obtain ⟨t,l,e⟩ := physical_growth s h j
  have c : count s = 4 := by decide
  rw [c] at e
  exact ⟨t,l,by change 128*2^j ≤ (run t (encode spin s)).length;omega⟩

end Wide
end SerialTag32
