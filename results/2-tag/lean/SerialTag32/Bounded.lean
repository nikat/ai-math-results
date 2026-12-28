import SerialTag32.FiniteControl
import SerialTag32.Source

/-! An auxiliary fixed-budget compiler. The entire bounded configuration
is kept in the control ring. An overflow is a silent absorbing state.
This is not the unbounded memory construction. -/
namespace SerialTag32
namespace Bounded
open Source Paired FiniteControl Loop

def escape : Bits → Bits
  | [] => [false]
  | b::bs => true :: b :: escape bs

def peel : Bits → Bits × Bits
  | true::b::bs => let p := peel bs; (b::p.1,p.2)
  | false::bs => ([],bs)
  | _ => ([],[])

@[simp] theorem peel_escape (xs ys : Bits) :
    peel (escape xs ++ ys) = (xs,ys) := by
  induction xs <;> simp [escape,peel, *]

def payload (u v : Bits) (tail : Bits) := escape u ++ (escape v ++ tail)
def result (bs : Bits) := ((peel bs).1,(peel (peel bs).2).1)

variable {m : Nat}
abbrev Config (m : Nat) := Source.State (Fin m)

def raw (s : Config m) :=
  true :: payload s.left s.right (escape (blanks s.pc.val))

def unpackState (m : Nat) : Bits → Option (Config m)
  | true :: bs =>
    let a := result bs
    let i := (peel (peel (peel bs).2).2).1.length
    if h : i < m then some ⟨⟨i,h⟩,a.1,a.2⟩ else none
  | _ => none

theorem parse (s : Config m) (tail : Bits) :
    unpackState m (raw s ++ tail) = some s := by
  simp [unpackState,raw,payload,result,List.append_assoc,s.pc.isLt]

def sink (n : Nat) := blanks n

theorem trap (m n : Nat) : unpackState m (sink n) = none := by cases n <;> rfl

def store (n : Nat) (s : Config m) : Bits :=
  if (raw s).length ≤ n then raw s ++ blanks (n-(raw s).length) else sink n

@[simp] theorem store_length (n : Nat) (s : Config m) : (store n s).length = n := by
  unfold store sink; split <;> simp <;> omega

def update (p : Program m) (n : Nat) (xs : Bits) :=
  match unpackState m xs.tail with
  | none => false :: sink n
  | some s => match Source.step p s with
    | none => true :: store n s
    | some t => false :: store n t

def code (p : Program m) (n : Nat) := machine (n+1) (update p n)
def state (n : Nat) (xs : Bits) := phase [] (n+1) xs
def exponent (p : Program m) (n : Nat) := ((code p n).body.length + 2).log2 + 1
def encode (p : Program m) (n : Nat) (s : Config m) : Word :=
  initial (code p n) (exponent p n) (state n (store n s))

theorem enough (p : Program m) (n : Nat) :
    (code p n).body.length + 2 ≤ 2^exponent p n := Nat.le_of_lt Nat.lt_log2_self

theorem valid (n : Nat) (xs : Bits) : Packet.Valid (state n xs) := by
  constructor
  · simp [state,phase,Control.flip,Control.pack,Control.registers,Fits]
  · intro d v h
    simp [state,phase,Control.flip,Control.pack,Control.registers] at h
    simp [Packet.addresses]; omega

theorem no_front : Control.high [] := by intro d v h;contradiction

def firsts : Bits → Bits
  | x::_::xs => x :: firsts xs
  | _ => []

theorem firsts_dup (xs : Bits) : firsts (duplicate xs ++ [true]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

def recover (data : List Cell) :=
  firsts (Ring.decode (toggled true (unpack 512 data))).tail

def decode (w : Word) :=
  (observe w).map fun data => result (recover data).tail

theorem recover_result (s : Config m) (n : Nat) (fits : (raw s).length ≤ n)
    {data : List Cell} (h : (Ring.decode (toggled true (unpack 512 data))).tail =
       duplicate (store n s ++ blanks (n+1)) ++ [true]) :
    result (recover data).tail = (s.left,s.right) := by
  rw [recover,h,firsts_dup]
  simp only [store,fits,↓reduceIte]
  simp [raw,payload,result,List.append_assoc]

theorem continue_cycle (p : Program m) (n : Nat) (w : Width (n+1)) (xs ys : Bits)
    (hx : xs.length = n) (hy : ys.length = n)
    (h : update p n (false::xs) = false::ys) :
    check (code p n) (state n xs) = false ∧
    next (code p n) (state n xs) = state n ys := by
  have a := cycle no_front w (update p n) xs ys false (by omega) (by omega) h
  exact ⟨a.1,a.2.2 rfl⟩

theorem stored (n : Nat) (s : Config m) (fits : (raw s).length ≤ n) :
    unpackState m (store n s) = some s := by
  simp only [store,fits,↓reduceIte,parse]

theorem reach (p : Program m) (n : Nat) (w : Width (n+1)) {s t : Config m}
    (fits : (raw s).length ≤ n) (h : Source.step p s = some t) :
    check (code p n) (state n (store n s)) = false ∧
    next (code p n) (state n (store n s)) = state n (store n t) :=
  continue_cycle p n w _ _ (store_length _ _) (store_length _ _)
    (by simp only [update,List.tail_cons,stored _ _ fits,h])

theorem overflow (p : Program m) (n : Nat) (w : Width (n+1)) :
    check (code p n) (state n (sink n)) = false ∧
    next (code p n) (state n (sink n)) = state n (sink n) :=
  continue_cycle p n w _ _ (blank_length _) (blank_length _)
    (by simp only [update,List.tail_cons,sink,show unpackState m (blanks n) = none from trap _ _])

theorem finish (p : Program m) (n : Nat) (w : Width (n+1)) {s : Config m}
    (fits : (raw s).length ≤ n) (h : Source.step p s = none) :
    let bs := state n (store n s)
    check (code p n) bs = true ∧
    ∀ data, (∀ d v, (d,v) ∈ output (code p n) bs → unpack d data = v) →
      result (recover data).tail = (s.left,s.right) := by
  have a : update p n (false::store n s) = true::store n s := by
    simp only [update,List.tail_cons,stored _ _ fits,h]
  have l : (store n s).length+1 = n+1 := by rw [store_length]
  exact ⟨(cycle no_front w (update p n) _ _ _ l l a).1,fun _ out =>
    recover_result s n fits (readback no_front w (update p n) _ _ l l a out)⟩

end Bounded
end SerialTag32
