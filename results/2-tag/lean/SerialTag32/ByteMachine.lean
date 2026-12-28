import SerialTag32.Transducer
import SerialTag32.Filtering

/-! Ideal byte machines. The caller sees plain bytes and requests a
capacity operation. The compiler tracks t, k and all parity corrections. -/
namespace SerialTag32
namespace ByteMachine
open Capacity Memory
open Device (Port)
open Paired (blanks blank_length)

structure Result where
  mode : Request
  report : Bool
  state : Bits

structure Machine where
  width : Nat
  send : Bits → Bits
  react : Bits → Bits → Result

structure Config where
  state : Bits
  t : Bool
  k : Bool
  u : Bits
  w : Bits

def frontOf (b : Config) := mem b.t b.k b.u b.w
def fields (b : Config) := b.t :: b.k :: b.state

def nextK (mode : Request) (k : Bool) := k ^^ (mode == .filterA)

def sync : Bool → Bits → Bits → Bool
  | _,r::rs,d::ds => sync (d ^^ r) rs ds
  | k,_,_ => k

theorem synced (k : Bool) (s xs : Bits) (h : xs.length = s.length) :
    sync k s (BytePort.recover k s xs) = foldX k xs := by
  induction s generalizing k xs with
  | nil => cases xs <;> simp_all [sync,foldX]
  | cons r rs ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have eq : (x ^^ k ^^ r ^^ r) = (k ^^ x) := by cases k <;> cases x <;> cases r <;> rfl
      rw [BytePort.recover,sync,eq,foldX,ih _ _ (Nat.succ.inj h)]

def control (M : Machine) : Transducer.Controller where
  width := M.width+2
  outgoing := fun b => M.send (b.drop 2)
  transition := fun b xs =>
    let t := b[0]?.getD false ^^ foldX false xs
    let k := b[1]?.getD false
    let s := b.drop 2
    let a := M.react s (BytePort.recover k (M.send s) xs)
    ⟨controls a.mode t,a.report,
      nextT a.mode t :: nextK a.mode (k ^^ foldX false xs) :: a.state⟩

/-- A size operation on the front blocks. -/
def Change (mode : Request) (t k : Bool) (u w u' w' : Bits) :=
  Port (Capacity.program masks) 16 (mem t k u w) (controls mode t)
    (mem (nextT mode t) (nextK mode k) u' w') (List.replicate 16 true)

theorem from_layout (mode : Request) (t k : Bool) (u w u' w' a b : Bits)
    (h : mem t k u w = layout t a b)
    (g : mem (nextT mode t) (nextK mode k) u' w' =
      layout (nextT mode t) (effect mode true a) (effect mode false b)) :
    Change mode t k u w u' w' := by
  unfold Change
  rw [h,g]
  exact Device.resize mode t a b

theorem idle (t k : Bool) (u w : Bits) :
    Change .idle t k (u ++ [false]) w (u ++ [false]) w := by
  obtain ⟨a,e,l⟩ := Growth.encode_end u false
  have b : mem t k (u ++ [false]) w = layout t (k::a) (Ring.encode w) :=
    Growth.mem_end t k false u a w e l
  apply from_layout _ _ _ _ _ _ _ _ _ b
  cases t <;> cases k <;> exact b

/-- An edge is one ordinary byte exchange, followed by a size command.
Its state transition depends on the received plain byte. -/
def Edge (M : Machine) (b : Config) (flag : Bool) (b' : Config) : Prop :=
  let s := M.send b.state
  s.length = 8 ∧ b'.state.length = M.width ∧
  ∃ d u w,
    Shrink.Calls b.u b.w s d u w ∧
    let k := sync b.k s d
    let t := b.t ^^ (b.k ^^ k)
    let a := M.react b.state d
    Change a.mode t k u w b'.u b'.w ∧
    a.report = flag ∧ a.state = b'.state ∧
    nextT a.mode t = b'.t ∧ nextK a.mode k = b'.k

def width (M : Machine) := 2^((M.width+27).log2+1)
def routine (M : Machine) := Assembly.compile (width M) (Transducer.logic (width M) (control M))
def Rep (M : Machine) (b : Config) (bs : Banks) :=
  ∃ v, Transducer.Represents (width M) (control M) (fields b) v ∧
    bs = Assembly.closed (frontOf b) v

theorem room (M : Machine) : (control M).width + 25 ≤ width M :=
  Nat.le_of_lt Nat.lt_log2_self

theorem cycle {M : Machine} {b b' : Config} {flag : Bool} {bs : Banks}
    (rep : Rep M b bs) (h : Edge M b flag b') :
    Loop.check (routine M) bs = flag ∧
    (flag = true → ∃ tail, Loop.output (routine M) bs = frontOf b' ++ tail) ∧
    (flag = false → Rep M b' (Loop.next (routine M) bs)) := by
  obtain ⟨v,hv,rfl⟩ := rep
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
    simp only [control,fields,List.drop_succ_cons,List.drop_zero,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,e,report,state,et,ek]
  unfold Change at change
  rw [et,ek] at change
  have step := Transducer.transaction (width M) (control M) (room M) (fields b) v hv
    (frontOf b) _ (frontOf b') xs (List.replicate 16 true) port
  rw [eq] at step
  obtain ⟨v',hv',result⟩ := step change (by simp [fields,ls,control])
  have big : 1 < width M := by have := room M;omega
  have z := Assembly.period (n := width M) ⟨_,rfl⟩ big result
  exact ⟨z.1,z.2.1,fun h => ⟨v',hv',z.2.2 h⟩⟩

end ByteMachine
end SerialTag32
