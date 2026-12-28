import SerialTag32.EcoFilters

/-! Insert the marker at the last free slot and keep exactly every
second mark. The pending code after the real end is flushed against
the first temporary end, leaving the second for FILTER A. -/
namespace SerialTag32.Eco
open Source Shrink
variable {m : Nat}

def hot (vs : Slots) := vs.map (fun x => (some x,true))
def alt : Bool → Slots → Rows
  | _, [] => []
  | f, x::xs => (some x,f) :: alt (!f) xs

def zeros (n : Nat) : Rows := List.replicate n filler

theorem hotTail (p : Program (m+1)) (i : Fin (m+1)) (x : Option Token) (xs : Slots)
    (q : Sym) (f : Bool) :
    Pass p (i,.sj q (some x,true) f) (stream (hot xs) ++ stop)
      (send q ++ data (alt f (x::xs))) (i,.sf) := by
  induction xs generalizing q f x with
  | nil =>
    have a : Pass p (i,.st (some (some x,f))) stop (byte (some x,f)) (i,.sf) :=
      single stop_ok (byte_ok _) rfl rfl
    rw [alt,data_cons,alt,data_nil,List.append_nil]
    exact .cons stop_ok (send_ok _) rfl (q:=(i,.st (some (some x,f))))
      (by cases f <;> rfl) a
  | cons y ys ih =>
    rw [show hot (y::ys) = (some y,true)::hot ys by rfl,stream,data_cons,
      List.append_assoc,List.append_assoc,alt,data_cons]
    apply Pass.cons (byte_ok _) (send_ok _) rfl
      (q:=(i,.sj (some (some x,f)) (some y,true) (!f)))
    · cases f <;> simp [tick,unpack_byte,save,next]
    · simpa only [send,stream,List.append_assoc] using ih y (some (some x,f)) (!f)

theorem holesTail (p : Program (m+1)) (i : Fin (m+1)) (vs : Slots)
    (ne : vs ≠ []) (n : Nat) (q : Sym) :
    Pass p (i,.sj q filler false) (stream (zeros n ++ hot vs) ++ stop)
      (send q ++ (blank (8*n) ++ (stop ++ data (alt false vs)))) (i,.sf) := by
  induction n generalizing q with
  | zero =>
    cases vs with
    | nil => contradiction
    | cons x xs =>
      change Pass p _ (stream ((some x,true)::hot xs) ++ stop)
        (send q ++ (stop ++ data (alt false (x::xs)))) _
      rw [stream,data_cons,List.append_assoc,List.append_assoc]
      apply Pass.cons (byte_ok _) (send_ok _) rfl (q:=(i,.sj none (some x,true) false))
      · simp [tick,unpack_byte,next];exact ⟨rfl,rfl⟩
      · simpa only [stream,send,List.append_assoc] using hotTail p i x xs none false
  | succ n ih =>
    rw [show zeros (n+1) = filler::zeros n by simp [zeros,List.replicate_succ],
      List.cons_append,stream,data_cons,List.append_assoc,List.append_assoc,
      show 8*(n+1)=8+8*n by omega,← blank_add,List.append_assoc]
    apply Pass.cons (byte_ok _) (send_ok _) rfl (q:=(i,.sj (some filler) filler false))
    · rfl
    · rw [← List.append_assoc (data _)]
      exact ih (some filler)

theorem prep (p : Program (m+1)) (i : Fin (m+1)) (t : Bool) (vs : Slots)
    (ne : vs ≠ []) (n : Nat) (len : n = 3*(alt false vs).length+2)
    (h : Wide.Buffer (2*short (alt false vs)) (stream (zeros (n+1) ++ hot vs))) :
    Wide.Buffer (2*short (alt false vs)) (stop ++ pre (alt false vs)) ∧
    Path p (bank (2*short (alt false vs)) t (i,.si) (stream (zeros (n+1) ++ hot vs)))
      (bank (2*short (alt false vs)) t (i,.sf) (stop ++ pre (alt false vs))) := by
  have eq : stream (zeros (n+1) ++ hot vs) = byte filler ++ stream (zeros n ++ hot vs) := by
    rw [show zeros (n+1) = filler::zeros n by simp [zeros,List.replicate_succ]]
    simp [stream]
  rw [eq] at h ⊢
  obtain ⟨a,b⟩ := transfer p (i,.si) _ _ h (byte_ok filler) stop_ok false
    (i,.sj none filler false) rfl t
  have c := (holesTail p i vs ne n none).all t a
  have e : pre (alt false vs) = blank (8*n) ++ (stop ++ data (alt false vs)) := by
    rw [pre,mask,pad,List.append_assoc,← List.append_assoc,blank_add,
      show 2*short (alt false vs)+8*(alt false vs).length=8*n by unfold short;omega]
  rw [e]
  exact ⟨c.1,(Path.one b).trans c.2⟩

end SerialTag32.Eco
