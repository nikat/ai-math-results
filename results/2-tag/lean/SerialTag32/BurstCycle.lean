import SerialTag32.BurstAssembly

/-! Establish the padding invariant at all three vector lookups and
on re-entry. The program counter occurs only once in each key. -/
namespace SerialTag32.Burst
open Device Transducer FiniteControl
open Paired (blanks blank_length)

theorem compact {d : Nat} {xs : Bits} {b : Bool} {n : Nat}
    (h : xs.length+1 ≤ d) : Short d (xs ++ (b::blanks n)) := by
  have e : xs ++ (b::blanks n) = (xs ++ [b]) ++ blanks n := by simp
  rw [e,Short,List.drop_append,List.drop_eq_nil_of_le (by simp;omega)]
  simp only [List.length_append,List.length_singleton,blank_length]
  rw [show xs.length+1+n-d = n-(d-(xs.length+1)) by omega]
  simp [blanks]

theorem transaction (n : Nat) (c : Controller) (room : c.width + 25 ≤ n)
    (s v : Bits) (sh : Short (c.width+25) (false::v)) (hv : Represents n c s v)
    (fr f fr' : Banks) (xs z : Bits)
    (h : Port (BytePort.program 8) 24 fr (BytePort.send (c.outgoing s)) f
      (BytePort.received xs))
    (r : Port (Capacity.program Capacity.masks) 16 f (c.transition s xs).request fr' z)
    (l : (c.transition s xs).state.length = c.width) :
    ∃ v', Represents n c (c.transition s xs).state v' ∧
      Short (c.width+25) (false::v') ∧
      Transaction n (c.width+25) (logic n c) fr v fr' (c.transition s xs).flag v' := by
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
  refine ⟨a.state ++ t,⟨l,final,t,rfl⟩,?_,f,b,d,p,a.request,z,q,h,r,sh,?_,?_,
    ⟨lv,first.1,?_,first.2⟩,⟨dp,second.1,?_,second.2⟩,⟨zq,final,?_,third.2⟩⟩
  · simp only [t,balance,List.nil_append,← List.cons_append]
    apply compact
    rw [List.length_cons,ls'];omega
  · unfold p balance
    rw [← List.append_assoc]
    apply compact
    rw [List.length_append,ld,ls];omega
  · unfold q balance
    rw [← List.append_assoc]
    apply compact
    rw [List.length_append,List.length_cons,r.output,ls'];omega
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


open ByteMachine Memory Capacity
def domain (M : Machine) := (control M).width + 25

def routine (M : Machine) := compile (width M) (domain M) (Transducer.logic (width M) (control M))
def Rep (M : Machine) (b : Config) (bs : Banks) :=
  ∃ v, Transducer.Represents (width M) (control M) (fields b) v ∧
    Short (domain M) (false::v) ∧ bs = Assembly.closed (frontOf b) v

theorem cycle {M : Machine} {b b' : Config} {flag : Bool} {bs : Banks}
    (rep : Rep M b bs) (h : Edge M b flag b') :
    Loop.check (routine M) bs = flag ∧
    (flag = true → ∃ tail, Loop.output (routine M) bs = frontOf b' ++ tail) ∧
    (flag = false → Rep M b' (Loop.next (routine M) bs)) := by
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
  have step := transaction (width M) (control M) (room M) (fields b) v sh hv
    (frontOf b) _ (frontOf b') xs (List.replicate 16 true) port
  rw [eq] at step
  obtain ⟨v',hv',sh',result⟩ := step change (by simp [fields,ls,ByteMachine.control])
  have big : 1 < width M := by have := room M;omega
  have z := period (room M) ⟨_,rfl⟩ big result
  exact ⟨z.1,z.2.1,fun h => ⟨v',hv',sh',z.2.2 h⟩⟩


end SerialTag32.Burst
