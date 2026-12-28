import SerialTag32.WideControl

/-! Individual raw bytes are exchanged with one byte of delay. The
last spare input byte is still present at the end of the scan. -/
namespace SerialTag32
namespace Wide
open Source ByteMachine
variable {m n : Nat}

theorem sweep (p : Program m) {v : Bits} {xs : Slots} (r : Reads v xs)
    (us : Bits) (h : Buffer n (v ++ us)) (q : Slot) (c : Cursor m) (t : Bool) :
    ∃ d w c', Byte d ∧ Buffer n (d ++ w) ∧
      target p c' = (scan p c xs).2 ∧
      w ++ last = us ++ encodeSlots (q :: (scan p c xs).1) ∧
      Trace (device p) (xs.length+1)
        (Fifo.config n (reg (tag q) c) (v ++ us) t false)
        (Fifo.config n (reg last c') (d ++ w) t false) := by
  induction r generalizing q c us with
  | @endPair d e hd he sd =>
    rw [List.append_assoc] at h ⊢
    have tickEq : tick p c (tag q) d = ⟨.idle,false,reg last c⟩ := by
      simp [tick,tag_ne,sd]
    obtain ⟨post,st⟩ := ordinary p c q d _ h hd _ (len p last ⟨rfl,rfl⟩ c) tickEq t
    rw [List.append_assoc] at post st
    exact ⟨e,_,c,he,post,rfl,by simp [scan,encodeSlots,List.append_assoc],.more st (.here _)⟩
  | @next d v x xs hd sx tail ih =>
    let a := accept p c x
    rw [List.append_assoc] at h ⊢
    have tickEq : tick p c (tag q) d = ⟨.idle,false,reg (tag a.1) a.2⟩ := by
      simp [tick,tag_ne,sx,a]
    obtain ⟨post,st⟩ := ordinary p c q d _ h hd _ (len p _ (tagByte _) _) tickEq t
    rw [List.append_assoc] at post st
    obtain ⟨b,w,c',hb,hw,e,eq,tr⟩ := ih _ post a.1 a.2
    refine ⟨b,w,c',hb,hw,e,?_,.more st tr⟩
    simpa only [List.append_assoc,scan,encodeSlots,a] using eq

theorem instruction (p : Program m) (i : Fin m) (xs : Slots) (v : Bits)
    (h : Buffer n v) (r : Reads v xs) (t : Bool) :
    ∃ d w c, Byte d ∧ Buffer n (d ++ w) ∧
      target p c = (execute p i xs).2 ∧ w ++ last = encodeSlots (execute p i xs).1 ∧
      Trace (device p) (xs.length+1) (Fifo.config n (entry p i) v t false)
        (Fifo.config n (reg last c) (d ++ w) t false) := by
  have z := sweep p r [] (by simpa using h) (openRow p i).1 (openRow p i).2 t
  simpa only [List.append_nil,List.nil_append,entry,execute] using z

theorem continue_step (p : Program m) (i j : Fin m) (xs : Slots) (v : Bits)
    (h : Buffer n v) (r : Reads v xs) (t : Bool) (go : (execute p i xs).2 = some j) :
    ∃ z, Buffer (2*n) z ∧ Reads z (thin (execute p i xs).1) ∧
      Trace (device p) (xs.length+2) (Fifo.config n (entry p i) v t false)
        (Fifo.config (2*n) (entry p j) z (!t) false) := by
  obtain ⟨d,w,c,hd,hw,tar,out,tr⟩ := instruction p i xs v h r t
  rw [go] at tar
  have hl : Byte last := ⟨rfl,rfl⟩
  have send := sends p _ hl c
  have mode : (device p).react (reg last c) d = ⟨.grow,false,entry p j⟩ := by
    rw [reacts p _ hl,tick,ite_eq_left rfl,flush,tar]
  obtain ⟨z,hz,rz,step⟩ := expand (device p) (reg last c) d w hw hd (by rw [send];exact hl)
    _ mode (entry_len p j) t _ (by rw [send];exact out)
  refine ⟨z,hz,rz,?_⟩
  exact snoc tr step
where
  snoc {M : Machine} {x y z : Config} {a : Nat}
      (tr : Trace M a x y) (step : Edge M y false z) : Trace M (a+1) x z := by
    induction tr with
    | here => exact .more step (.here _)
    | more e _ ih => exact .more e (ih step)

theorem final_step (p : Program m) (i : Fin m) (xs : Slots) (v : Bits)
    (h : Buffer n v) (r : Reads v xs) (t : Bool) (stop : (execute p i xs).2 = none) :
    ∃ b f, Trace (device p) (xs.length+1) (Fifo.config n (entry p i) v t false) b ∧
      Edge (device p) b true f ∧ Memory.stream f.u f.w = encodeSlots (execute p i xs).1 ∧
      Ring.Size f.u ∧ Ring.Size f.w := by
  obtain ⟨d,w,c,hd,hw,tar,out,tr⟩ := instruction p i xs v h r t
  rw [stop] at tar
  have hl : Byte last := ⟨rfl,rfl⟩
  have send := sends p _ hl c
  have mode : (device p).react (reg last c) d = ⟨.idle,true,reg last c⟩ := by
    rw [reacts p _ hl,tick,ite_eq_left rfl,flush,tar]
  obtain ⟨post,st⟩ := Wide.idle (device p) (reg last c) d w hw hd (by rw [send];exact hl)
    _ _ mode (len p _ hl c) t
  rw [send] at st post
  obtain ⟨a,b,e⟩ := sizes post
  exact ⟨_,_,tr,st,e.trans out,by change Ring.Size (Fifo.a _ _);unfold Ring.Size;rw [a];exact post.size,
    by change Ring.Size (Fifo.b _ _);unfold Ring.Size;rw [b];exact post.size⟩

end Wide
end SerialTag32
