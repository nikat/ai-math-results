import SerialTag32.EcoPrepare

/-! After the second filter copy up through the end with one byte
of delay. The trailing zero half then precedes the live suffix. -/
namespace SerialTag32.Eco
open Source Shrink Sorting
variable {m : Nat}

theorem copyAlign (p : Program (m+1)) (i : Fin (m+1)) (x : Row) (xs : Rows) :
    Pass p (i,.align x) (stream xs) (byte x ++ data xs) (i,.turn) := by
  induction xs generalizing x with
  | nil =>
    rw [data_nil,List.append_nil]
    exact single stop_ok (byte_ok x) rfl rfl
  | cons y ys ih =>
    rw [stream,data_cons,List.append_assoc]
    exact .cons (byte_ok _) (byte_ok _) rfl (q:=(i,.align y))
      (by simp [tick,unpack_byte,next]) (ih _)

theorem zeros_data (n : Nat) : data (zeros n) = blank (8*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show zeros (n+1) = filler::zeros n by simp [zeros,List.replicate_succ],
      data_cons,ih,show 8*(n+1)=8+8*n by omega,← blank_add];rfl

def aligned (xs : Rows) := zeros (xs.length+1) ++ xs

theorem halfBuffer (xs : Rows) (sz : ∃ k : Nat, short xs = 2^k) :
    Wide.Buffer (short xs) (halfStream xs) := by
  have l : (stream xs).length = short xs := by rw [stream_len,short];omega
  refine ⟨sz,⟨xs.length,by unfold short;omega⟩,?_,?_⟩
  · rw [halfStream,List.length_append,l,blank_length];omega
  intro j hj
  rw [halfStream,List.length_append,blank_length] at hj
  rw [halfStream]
  by_cases h : 8*j+7 < (stream xs).length
  · rw [List.getElem?_append_left h];exact safe xs j h
  rw [List.getElem?_append_right (by omega),blank,List.getElem?_replicate,ite_eq_left (by omega)]

theorem align (p : Program (m+1)) (i : Fin (m+1)) (t : Bool) (xs : Rows)
    (sz : ∃ j : Nat, short xs = 2^j) :
    Wide.Buffer (short xs) (stream (aligned xs)) ∧
    Path p (bank (short xs) t (i,.align filler) (halfStream xs))
      (bank (short xs) t (i,.sort) (stream (aligned xs))) := by
  obtain ⟨a,r⟩ := (copyAlign p i filler xs).run t (blank (short xs)) (halfBuffer xs sz)
  have e : blank (short xs) ++ (byte filler ++ data xs) =
      byte filler ++ (blank (short xs) ++ data xs) := by
    rw [show byte filler = blank 8 by rfl,← List.append_assoc,← List.append_assoc,
      blank_add,blank_add,Nat.add_comm (short xs)]
  rw [e] at a r
  obtain ⟨b,s⟩ := transfer p (i,.turn) _ _ a (byte_ok filler) stop_ok false (i,.sort) rfl t
  have z : stream (aligned xs) = (blank (short xs) ++ data xs) ++ stop := by
    rw [stream,aligned,data_append,zeros_data,show 8*(xs.length+1)=short xs by unfold short;omega]
  rw [z]
  exact ⟨b,r.trans (.one s)⟩

theorem alt_size (vs : Slots) (f : Bool) : (alt f vs).length = vs.length := by
  induction vs generalizing f <;> simp [alt, *]

theorem alt_effect (vs : Slots) (f : Bool) :
    load (alt f vs) = vs ∧ weight (alt f vs) = (vs.length+f.toNat)/2 := by
  induction vs generalizing f with
  | nil => cases f <;> exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    specialize ih (!f)
    cases f <;> simp [alt,weight,marks,mark,contents,load,codes] at ih ⊢ <;> exact ⟨ih.1,by omega⟩

theorem detect (vs : List Token) (f : Bool) (par : vs.length%2 = f.toNat) :
    let xs := alt f (vs.map some ++ [none])
    Sweep (pad xs) (data xs) .last := by
  induction vs generalizing f with
  | nil =>
    cases f with
    | true => contradiction
    | false => exact Sweep.single (a:=blank 8) (b:=byte (sep,false)) rfl (byte_ok _)
  | cons x vs ih =>
    let ys := alt (!f) (vs.map some ++ [none])
    change Sweep (pad ((some (some x),f)::ys)) (data ((some (some x),f)::ys)) .last
    rw [pad,List.length_cons,show 8*(ys.length+1)=8+8*ys.length by omega,← blank_add,data_cons]
    apply Sweep.more (a:=blank 8) rfl (byte_ok _)
    · rw [(xor_zero _ _ (byte_ok _).1).2,after,unpack_byte];simp [sep]
    · apply ih
      cases f <;> simp at par ⊢ <;> omega

theorem aligned_effect (xs : Rows) :
    (aligned xs).length = 2*(xs.length+1)-1 ∧
    load (aligned xs) = load xs ∧ weight (aligned xs) = weight xs := by
  have h (n : Nat) : load (zeros n ++ xs) = load xs ∧ weight (zeros n ++ xs) = weight xs := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => rw [show zeros (n+1) = filler::zeros n by simp [zeros,List.replicate_succ]]; exact ih
  exact ⟨by simp [aligned,zeros];omega,h _⟩

end SerialTag32.Eco
