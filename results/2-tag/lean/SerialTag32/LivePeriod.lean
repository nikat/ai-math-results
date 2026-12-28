import SerialTag32.LiveAssembly

/-! Maximum literal word length during one legal byte transition. -/
namespace SerialTag32.Live
open Space ByteMachine Memory Capacity

theorem periodBound {M : Machine} {b b' : Config} {flag : Bool} {bs : Banks}
    (rep : Burst.Rep M b bs) (h : Edge M b flag b') :
    Peak (peak (b.u.length+b.w.length+4*width M+9)) (Burst.routine M).body bs := by
  obtain ⟨v,hv,sh,rfl⟩ := rep
  obtain ⟨hs,ls,d,u,w,call,change,report,state,et,ek⟩ := h
  obtain ⟨xs,l,e,port⟩ := Device.byte call hs b.t b.k
  have k : sync b.k (M.send b.state) d = (b.k ^^ foldX false xs) := by
    rw [← e,synced _ _ _ (l.trans hs.symm),Ring.fold_in]
  have t : (b.t ^^ (b.k ^^ sync b.k (M.send b.state) d)) = (b.t ^^ foldX false xs) := by
    rw [k,← Bool.xor_assoc b.k b.k,Bool.xor_self,Bool.false_xor]
  rw [t,k] at change
  rw [t] at et
  rw [k] at ek
  have eq : (control M).transition (fields b) xs =
      ⟨controls (M.react b.state d).mode (b.t ^^ foldX false xs),flag,fields b'⟩ := by
    simp only [ByteMachine.control,fields,List.drop_succ_cons,List.drop_zero,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,e,report,state,et,ek]
  unfold Change at change
  rw [et,ek] at change
  have step := Burst.transaction (width M) (control M) (room M) (fields b) v sh hv
    (frontOf b) _ (frontOf b') xs (List.replicate 16 true) port
  rw [eq] at step
  obtain ⟨_,_,_,result⟩ := step change (by simp [fields,ls,ByteMachine.control])
  have big : 1 < width M := by have := room M;omega
  exact assemble (room M) ⟨_,rfl⟩ big result (by
    simp [frontOf,mem,Memory.front,dataSize,Ring.encode_length];omega)

def limit (M : Machine) (N : Nat) :=
  budget (Burst.exponent M) (4*peak (N+N+4*width M+9))

def current (M : Machine) (b : Config) (w : Word) :=
  ∃ bs j, Packet.Valid bs ∧ Burst.Rep M b bs ∧
    w = Loop.At (Burst.routine M) (Burst.exponent M) (2^Burst.exponent M*j) bs

variable {M : Machine} {b c : Config} {w : Word} {N : Nat}

theorem byteStep (h : current M b w) (e : Edge M b false c)
    (u : b.u.length ≤ N) (v : b.w.length ≤ N) :
    ∃ z, Forward (limit M N) w z ∧ current M c z := by
  obtain ⟨bs,j,hv,r,rfl⟩ := h
  obtain ⟨test,_,go⟩ := Burst.cycle r e
  have a := (periodBound r e).mono
    (show _ ≤ peak (N+N+4*width M+9) by unfold peak widen;omega)
  obtain ⟨valid,s⟩ := iterate _ (Burst.exponent M) j (Nat.le_of_lt Nat.lt_log2_self) hv test a
  exact ⟨_,s,_,j+1,valid,go rfl,rfl⟩

theorem reportStep (h : current M b w) (e : Edge M b true c)
    (u : b.u.length ≤ N) (v : b.w.length ≤ N) :
    Forever (limit M N) w := by
  obtain ⟨bs,j,hv,r,rfl⟩ := h
  have a := (periodBound r e).mono
    (show _ ≤ peak (N+N+4*width M+9) by unfold peak widen;omega)
  exact terminal _ _ j (Nat.le_of_lt Nat.lt_log2_self) hv (Burst.cycle r e).1 a

end SerialTag32.Live
