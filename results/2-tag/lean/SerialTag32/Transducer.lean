import SerialTag32.Assembly

/-! From a byte controller to the physical periodic program. Each call
uses one extra control bit to balance parity. This bit is internal and
does not constrain the controller's transition function. -/
namespace SerialTag32
namespace Transducer
open Assembly Device FiniteControl
open Paired (blanks blank_length)
open Memory (fold_append)

structure Answer where
  request : Bits
  flag : Bool
  state : Bits

structure Controller where
  width : Nat
  outgoing : Bits → Bits
  transition : Bits → Bits → Answer

def cut (offset width : Nat) (xs : Bits) := (xs.drop offset).take width

theorem cut_spec (d b : Nat) (x s r : Bits) (h : x.length = d) (e : s.length = b) :
    cut d b (x ++ (s ++ r)) = s := by
  rw [cut,← h,← e,List.drop_left,List.take_left]

def balance (n : Nat) (old head s : Bits) :=
  let diff := foldX false (head ++ s) ^^ foldX false old
  s ++ (diff :: blanks (n-(head.length+s.length+1)))

theorem zero (b : Bool) (n : Nat) : foldX b (blanks n) = b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Paired.blank_next,foldX,Bool.xor_false,ih]

theorem balance_spec (n : Nat) (old x s : Bits)
    (e : x.length+s.length+1 ≤ n) :
    (x ++ balance n old x s).length = n ∧
    foldX false old = foldX false (x ++ balance n old x s) := by
  constructor
  · simp [balance];omega
  · rw [balance,← List.append_assoc,fold_append,foldX,zero,
      ← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

def extract : Bits → Bits
  | _::x::_::xs => x::extract xs
  | _ => []

theorem extract_spec (xs : Bits) : extract (BytePort.received xs) = xs := by
  induction xs <;> simp [BytePort.received,extract, *]

def logic (n : Nat) (c : Controller) : Logic where
  before := fun w =>
    let s := cut 1 c.width w
    let x := BytePort.send (c.outgoing s)
    x ++ balance n w x s
  between := fun w =>
    let s := cut 24 c.width w
    let xs := extract (w.take 24)
    let a := c.transition s xs
    a.request ++ balance n w a.request (a.flag :: a.state)
  after := fun w =>
    let s := cut 16 (c.width+1) w
    s ++ balance n w s []

def Represents (n : Nat) (c : Controller) (s v : Bits) : Prop :=
  s.length = c.width ∧ v.length+1 = n ∧ ∃ tail, v = s ++ tail

theorem transaction (n : Nat) (c : Controller) (room : c.width + 25 ≤ n)
    (s v : Bits) (hv : Represents n c s v)
    (fr f fr' : Banks) (xs z : Bits)
    (h : Port (BytePort.program 8) 24 fr (BytePort.send (c.outgoing s)) f
      (BytePort.received xs))
    (r : Port (Capacity.program Capacity.masks) 16 f (c.transition s xs).request fr' z)
    (l : (c.transition s xs).state.length = c.width) :
    ∃ v', Represents n c (c.transition s xs).state v' ∧
      Transaction n (logic n c) fr v fr' (c.transition s xs).flag v' := by
  obtain ⟨ls,lv,tail,hv⟩ := hv
  let a := c.transition s xs
  let b := BytePort.send (c.outgoing s)
  let d := BytePort.received xs
  let p := balance n (false::v) b s
  have lb : b.length = 24 := h.input
  have ld : d.length = 24 := h.output
  have la : a.request.length = 16 := r.input
  have ls' : a.state.length = c.width := l
  have first := balance_spec n (false::v) b s (by omega)
  have dp : (d ++ p).length = n := by
    simpa only [List.length_append,lb,ld,p] using first.1
  let q := balance n (d ++ p) a.request (a.flag :: a.state)
  have second := balance_spec n (d ++ p) a.request (a.flag :: a.state)
    (by rw [List.length_cons];omega)
  have zq : (z ++ q).length = n := by
    simpa only [List.length_append,la,r.output,q] using second.1
  let t := balance n (z ++ q) (a.flag :: a.state) []
  have third := balance_spec n (z ++ q) (a.flag :: a.state) []
    (by simp;omega)
  have final : (a.state ++ t).length + 1 = n := third.1
  refine ⟨a.state ++ t,⟨l,final,t,rfl⟩,f,b,d,p,a.request,z,q,h,r,
    ⟨lv,first.1,?_,first.2⟩,⟨dp,second.1,?_,second.2⟩,⟨zq,final,?_,third.2⟩⟩
  · have get : cut 1 c.width (false::v) = s := by
      rw [hv];exact cut_spec 1 _ [false] _ _ rfl ls
    dsimp only [logic];rw [get]
  · have get : cut 24 c.width (d ++ p) = s := cut_spec _ _ d _ _ ld ls
    have read : (d ++ p).take 24 = d := by rw [← ld,List.take_left]
    dsimp only [logic]
    rw [get,read,show extract d = xs from extract_spec xs]
  · have get : cut 16 (c.width+1) (z ++ q) = a.flag :: a.state :=
      cut_spec _ _ z _ _ r.output (by simp [ls'])
    dsimp only [logic];rw [get]
    rfl

end Transducer
end SerialTag32
