import SerialTag32.EcoReg

/-! Certificates for segments ending immediately before a resize or
report. Every tick consumes exactly one byte and one pending output. -/
namespace SerialTag32
namespace Eco
open Source ByteMachine
variable {m n : Nat} {p : Program (m+1)}

def bank (n : Nat) (t : Bool) (q : Reg (m+1)) (v : Bits) :=
  Fifo.config n (reg q.1 q.2) v t false

def Path (p : Program (m+1)) (b c : Config) :=
  ∃ j, Trace (machine p) j b c

theorem append_trace {M : Machine} {a b c : Config} {i j : Nat}
    (s : Trace M i a b) (r : Trace M j b c) : Trace M (i+j) a c := by
  induction s with
  | here => rw [Nat.zero_add];exact r
  | more e _ ih => rw [Nat.succ_add];exact .more e (ih r)

theorem Path.trans {a b c : Config} (s : Path p a b) (r : Path p b c) : Path p a c := by
  obtain ⟨_,s⟩ := s
  obtain ⟨_,r⟩ := r
  exact ⟨_,append_trace s r⟩

theorem Path.one {a b : Config} (s : Edge (machine p) a false b) : Path p a b :=
  ⟨1,.more s (.here _)⟩

inductive Pass (p : Program (m+1)) : Reg (m+1) → Bits → Bits → Reg (m+1) → Prop where
  | nil (q) : Pass p q [] [] q
  | cons {i ph d r x y q q'}
      (read : Wide.Byte d) (write : Wide.Byte r)
      (send : outgoing ph = r)
      (act : tick p i ph d = (.idle,false,q))
      (tail : Pass p q x y q') :
      Pass p (i,ph) (d ++ x) (r ++ y) q'

theorem Pass.follow {q q' q'' : Reg (m+1)} {x y u v : Bits}
    (a : Pass p q x y q') (b : Pass p q' u v q'') : Pass p q (x ++ u) (y ++ v) q'' := by
  induction a with
  | nil => exact b
  | cons hd hr e l _ ih =>
    rw [List.append_assoc,List.append_assoc]
    exact .cons hd hr e l (ih b)

theorem transfer (p : Program (m+1)) (q : Reg (m+1)) (x v : Bits)
    (h : Wide.Buffer n (x ++ v)) (hx : Wide.Byte x) (hr : Wide.Byte (outgoing q.2))
    (flag : Bool) (s : Reg (m+1))
    (a : tick p q.1 q.2 x = (.idle,flag,s)) (t : Bool) :
    Wide.Buffer n (v ++ outgoing q.2) ∧
    Edge (machine p) (bank n t q (x ++ v)) flag (bank n t s (v ++ outgoing q.2)) := by
  have e : (machine p).react (reg q.1 q.2) x = ⟨.idle,flag,reg s.1 s.2⟩ := by
    rw [reacts,a];rfl
  have b := Wide.idle (machine p) (reg q.1 q.2) x v h hx (by rw [sends];exact hr)
    _ _ e (len _ _) t
  rw [sends] at b
  exact b

theorem Pass.run {q q' : Reg (m+1)} {x y : Bits} (a : Pass p q x y q')
    (t : Bool) (v : Bits) (h : Wide.Buffer n (x ++ v)) :
    Wide.Buffer n (v ++ y) ∧ Path p (bank n t q (x ++ v)) (bank n t q' (v ++ y)) := by
  induction a generalizing v with
  | nil => simp only [List.append_nil,List.nil_append] at *;exact ⟨h,0,.here _⟩
  | @cons i ph d r x y q q' hd hr send act _ ih =>
    rw [List.append_assoc] at h ⊢
    have step := transfer p (i,ph) d (x ++ v) h hd (by rw [show (i,ph).2=ph by rfl,send];exact hr)
      false q act t
    dsimp only at step
    rw [send,List.append_assoc] at step
    obtain ⟨a,b⟩ := ih (v ++ r) step.1
    rw [List.append_assoc] at a b
    exact ⟨a,(Path.one step.2).trans b⟩

theorem Pass.all {q q' : Reg (m+1)} {x y : Bits} (a : Pass p q x y q')
    (t : Bool) (h : Wide.Buffer n x) :
    Wide.Buffer n y ∧ Path p (bank n t q x) (bank n t q' y) := by
  simpa using a.run t [] (by simpa using h)

theorem stop_ok : Wide.Byte stop := ⟨rfl,rfl⟩
theorem six_ok : Wide.Byte raw6 := ⟨rfl,rfl⟩

theorem single {i : Fin (m+1)} {ph : Phase} {d r : Bits} {q : Reg (m+1)}
    (hd : Wide.Byte d) (hr : Wide.Byte r) (s : outgoing ph = r)
    (a : tick p i ph d = (.idle,false,q)) : Pass p (i,ph) d r q := by
  simpa using Pass.cons hd hr s a (.nil q)

end Eco
end SerialTag32
