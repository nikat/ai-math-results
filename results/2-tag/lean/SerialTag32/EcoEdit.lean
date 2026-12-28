import SerialTag32.EcoCanonical

/-! EXEC carries a previous byte. POP consumes only the first matching
slot, even when a later bit belongs to the same stack. -/
namespace SerialTag32.Eco
open Source
variable {m : Nat} {p : Program (m+1)} {i j e z o : Fin (m+1)} {s : Bool}

theorem copyPass (p : Program (m+1)) (i : Fin (m+1)) (q : Sym) (d : Bool)
    (xs : Rows) (miss : d = false → ∀ c, hit (p i) c = none) :
    Pass p (i,.exec q d) (stream xs) (send q ++ data xs)
      (if d then i else fallback i (p i),.turn) := by
  induction xs generalizing q with
  | nil =>
    simpa only [data_nil,List.append_nil,show stream [] = stop by rfl] using
      (single (p:=p) (i:=i) (ph:=.exec q d) (q:=(if d then i else fallback i (p i),.turn))
        stop_ok (send_ok q) rfl rfl)
  | cons x xs ih =>
    rw [stream,data_cons,List.append_assoc]
    apply Pass.cons (byte_ok x) (send_ok q) rfl (q:=(i,.exec (some x) d))
    · cases d
      · simp [tick,unpack_byte,editing,miss rfl]
      · simp [tick,unpack_byte,editing]
    · exact ih _

def tag (C : Nat) (xs : Slots) := decide (xs.length+2 < C/4)

theorem row_cons (C : Nat) (x : Option Token) (xs : Slots) :
    rows C (x::xs) = (wrap x,tag C xs) :: rows C xs := by
  have a : (xs.length + 1 < C/4-1) = (xs.length+2 < C/4) := propext (by omega)
  simp [rows,book,paint,a,tag]

theorem popPass (cmd : p i = .pop s e z o) (C : Nat) (xs : Slots) (q : Sym) :
    Pass p (i,.exec q false) (stream (rows C xs))
      (send q ++ data (rows C (removeTop s xs).2))
      (choose e z o (removeTop s xs).1,.turn) := by
  induction xs generalizing q with
  | nil =>
    let a : Row := (sep,decide (0<C/4-1))
    have last : Pass p (i,.exec (some a) false) stop (byte a) (e,.turn) :=
      single stop_ok (byte_ok _) rfl (by simp [tick,unpack_stop,cmd,fallback,next])
    change Pass p _ (byte a ++ stop) (send q ++ byte a) (e,.turn)
    exact .cons (byte_ok a) (send_ok _) rfl (q:=(i,.exec (some a) false))
      (by simp [tick,unpack_byte,editing,cmd,a,hit,sep]) last
  | cons x xs ih =>
    have len : tag C (removeTop s xs).2 = tag C xs := by
      rw [tag,(pop_correct s xs).2.2.2];rfl
    rw [row_cons,stream,data_cons,List.append_assoc]
    have skip (h : hit (p i) (wrap x) = none)
        (u : removeTop s (x::xs) = ((removeTop s xs).1,x :: (removeTop s xs).2)) :
        Pass p (i,.exec q false) (byte (wrap x,tag C xs) ++ stream (rows C xs))
          (send q ++ data (rows C (removeTop s (x::xs)).2))
          (choose e z o (removeTop s (x::xs)).1,.turn) := by
      rw [u];dsimp only
      rw [row_cons,len,data_cons]
      exact .cons (byte_ok _) (send_ok q) rfl (q:=(i,.exec (some (wrap x,tag C xs)) false))
        (by simp [tick,unpack_byte,editing,h]) (ih _)
    rcases x with _ | ⟨a,b⟩
    · exact skip (by rw [cmd];rfl) rfl
    by_cases h : a = s
    · subst a
      rw [removeTop,ite_eq_left rfl];dsimp only
      rw [row_cons,data_cons]
      apply Pass.cons (byte_ok _) (send_ok q) rfl
        (q:=((if b then o else z),.exec (some (none,tag C xs)) true))
      · simp [tick,unpack_byte,editing,cmd,wrap,hit]
      · cases b <;> exact copyPass _ _ _ true _ (by simp)
    · exact skip (by simp [cmd,wrap,hit,h]) (by simp [removeTop,h])

def runEdit (i : Fin m) (cmd : Instr (Fin m)) (xs : Slots) := (edit cmd xs).getD (i,xs)

theorem execPass (p : Program (m+1)) (i : Fin (m+1)) (C : Nat) (xs : Slots)
    (q : Sym) :
    let r := runEdit i (p i) (none::xs)
    Pass p (i,.exec q false) (stream (rows C (none::xs))) (send q ++ data (rows C r.2))
      (r.1,.turn) := by
  cases h : p i with
  | halt | jump =>
    simpa only [Bool.false_eq_true,ite_false,h,fallback,runEdit,edit,Option.getD] using
      copyPass p i q false (rows C (none::xs)) (by intros;rw [h];rfl)
  | pop s e z o => exact popPass h C _ q
  | push s b j =>
    change Pass p _ _ (send q ++ data (rows C (some (s,b)::xs))) (j,.turn)
    rw [row_cons,row_cons,stream,data_cons,List.append_assoc,data_cons]
    apply Pass.cons (byte_ok _) (send_ok q) rfl
      (q:=(j,.exec (some (wrap (some (s,b)),tag C xs)) true))
    · simp [tick,unpack_byte,editing,h,wrap,hit,atom]
    · exact copyPass _ _ _ true _ (by simp)

end SerialTag32.Eco
