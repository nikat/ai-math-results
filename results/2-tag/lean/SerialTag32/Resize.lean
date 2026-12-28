import SerialTag32.SizePort

/-! The sixteen-command identity on banks of arbitrary lengths. Only
the small front computation is finite. The large words remain variables. -/
namespace SerialTag32
namespace Capacity
open Control

def many : Bits → Bits → Bits
  | [], v => v
  | x :: xs, v => many xs (toggled x v)

def toggles (mode : Request) (t chooseA : Bool) (v : Bits) : Bits :=
  let g := mode == .grow
  let f := mode == .filterA
  let u := mode == .filterB
  let z := !(t ^^ g ^^ f ^^ u)
  let init := many [!(g ^^ u),true,g ^^ f] v
  let special := replaceBank false (g ^^ (if chooseA then f else u)) g init
  many [u,true,false,true,u,z,false,false,false,z,u,false] special

def nextT (mode : Request) (t : Bool) :=
  t ^^ (mode == .grow) ^^ (mode == .filterA)

def side (t0 t1 t2 v : Bits) (a b : Bits) : Banks :=
  [(2097152,t0),(524288,t1),(131072,t2),(32768,a),(8192,v),(2048,b)]

def largeStep (p q : Bool) (a : Bits) := replaceBank false p q a

def four (ms : List Nat) (xs : Bits) (w : Banks) :=
  applyAll (ms.map frontMask) xs w

/- Each equality checks four physical operations. This grouping keeps
normalization bounded without specializing either large bank. -/
private theorem trace00 (a b : Bits) :
    applyAll masks (controls .idle false) (layout false a b) =
      layout (nextT .idle false) (toggles .idle false true a) (toggles .idle false false b) := by
  let a1 := largeStep false false (many [true,true,false] a)
  let b1 := largeStep false false (many [true,true,false] b)
  have e0 : four [0,5,0,20] [true,true,false,false] (layout false a b) =
      side [true] [true,true] [true] [true] a1 b1 := by rfl
  let a2 := many [false,true,false,true] a1
  let b2 := many [false,true,false,true] b1
  have e1 : four [0,0,16,0] [false,true,false,true] (side [true] [true,true] [true] [true] a1 b1) =
      side [true] [true,true] [true] [false] a2 b2 := by rfl
  let a3 := many [false,true,false,false] a2
  let b3 := many [false,true,false,false] b2
  have e2 : four [0,0,6,3] [false,true,false,false] (side [true] [true,true] [true] [false] a2 b2) =
      side [true] [false,true] [true] [true] a3 b3 := by rfl
  let a4 := many [false,true,false,false] a3
  let b4 := many [false,true,false,false] b3
  have e3 : four [5,1,0,0] [false,true,false,false] (side [true] [false,true] [true] [true] a3 b3) =
      side [false] [false] [false] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,true,false,false] (four [0,0,6,3] [false,true,false,false] (four [0,0,16,0] [false,true,false,true] (four [0,5,0,20] [true,true,false,false] (layout false a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

private theorem trace01 (a b : Bits) :
    applyAll masks (controls .idle true) (layout true a b) =
      layout (nextT .idle true) (toggles .idle true true a) (toggles .idle true false b) := by
  let a1 := largeStep false false (many [true,true,false] a)
  let b1 := largeStep false false (many [true,true,false] b)
  have e0 : four [0,5,0,20] [true,true,false,false] (layout true a b) =
      side [false] [true] [true] [true] a1 b1 := by rfl
  let a2 := many [false,true,false,true] a1
  let b2 := many [false,true,false,true] b1
  have e1 : four [0,0,16,0] [false,true,false,true] (side [false] [true] [true] [true] a1 b1) =
      side [false] [true] [true] [false] a2 b2 := by rfl
  let a3 := many [false,false,false,false] a2
  let b3 := many [false,false,false,false] b2
  have e2 : four [0,0,6,3] [false,false,false,false] (side [false] [true] [true] [false] a2 b2) =
      side [true] [true] [true] [false] a3 b3 := by rfl
  let a4 := many [false,false,false,false] a3
  let b4 := many [false,false,false,false] b3
  have e3 : four [5,1,0,0] [false,false,false,false] (side [true] [true] [true] [false] a3 b3) =
      side [true] [true] [true] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,false,false,false] (four [0,0,6,3] [false,false,false,false] (four [0,0,16,0] [false,true,false,true] (four [0,5,0,20] [true,true,false,false] (layout true a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

private theorem trace10 (a b : Bits) :
    applyAll masks (controls .grow false) (layout false a b) =
      layout (nextT .grow false) (toggles .grow false true a) (toggles .grow false false b) := by
  let a1 := largeStep true true (many [false,true,true] a)
  let b1 := largeStep true true (many [false,true,true] b)
  have e0 : four [0,5,0,20] [false,true,true,false] (layout false a b) =
      side [false] [true] [true] [true] a1 b1 := by rfl
  let a2 := many [false,true,false,true] a1
  let b2 := many [false,true,false,true] b1
  have e1 : four [0,0,16,0] [false,true,false,true] (side [false] [true] [true] [true] a1 b1) =
      side [false] [true] [true] [false] a2 b2 := by rfl
  let a3 := many [false,false,false,false] a2
  let b3 := many [false,false,false,false] b2
  have e2 : four [0,0,6,3] [false,false,false,false] (side [false] [true] [true] [false] a2 b2) =
      side [true] [true] [true] [false] a3 b3 := by rfl
  let a4 := many [false,false,false,false] a3
  let b4 := many [false,false,false,false] b3
  have e3 : four [5,1,0,0] [false,false,false,false] (side [true] [true] [true] [false] a3 b3) =
      side [true] [true] [true] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,false,false,false] (four [0,0,6,3] [false,false,false,false] (four [0,0,16,0] [false,true,false,true] (four [0,5,0,20] [false,true,true,false] (layout false a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

private theorem trace11 (a b : Bits) :
    applyAll masks (controls .grow true) (layout true a b) =
      layout (nextT .grow true) (toggles .grow true true a) (toggles .grow true false b) := by
  let a1 := largeStep true true (many [false,true,true] a)
  let b1 := largeStep true true (many [false,true,true] b)
  have e0 : four [0,5,0,20] [false,true,true,false] (layout true a b) =
      side [true] [true,true] [true] [true] a1 b1 := by rfl
  let a2 := many [false,true,false,true] a1
  let b2 := many [false,true,false,true] b1
  have e1 : four [0,0,16,0] [false,true,false,true] (side [true] [true,true] [true] [true] a1 b1) =
      side [true] [true,true] [true] [false] a2 b2 := by rfl
  let a3 := many [false,true,false,false] a2
  let b3 := many [false,true,false,false] b2
  have e2 : four [0,0,6,3] [false,true,false,false] (side [true] [true,true] [true] [false] a2 b2) =
      side [true] [false,true] [true] [true] a3 b3 := by rfl
  let a4 := many [false,true,false,false] a3
  let b4 := many [false,true,false,false] b3
  have e3 : four [5,1,0,0] [false,true,false,false] (side [true] [false,true] [true] [true] a3 b3) =
      side [false] [false] [false] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,true,false,false] (four [0,0,6,3] [false,true,false,false] (four [0,0,16,0] [false,true,false,true] (four [0,5,0,20] [false,true,true,false] (layout true a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

private theorem trace20 (a b : Bits) :
    applyAll masks (controls .filterA false) (layout false a b) =
      layout (nextT .filterA false) (toggles .filterA false true a) (toggles .filterA false false b) := by
  let a1 := largeStep true false (many [true,true,true] a)
  let b1 := largeStep false false (many [true,true,true] b)
  have e0 : four [0,5,0,20] [true,true,true,false] (layout false a b) =
      side [false] [false,false] [false] [true] a1 b1 := by rfl
  let a2 := many [false,true,false,true] a1
  let b2 := many [false,true,false,true] b1
  have e1 : four [0,0,16,0] [false,true,false,true] (side [false] [false,false] [false] [true] a1 b1) =
      side [false] [false,false] [false] [false] a2 b2 := by rfl
  let a3 := many [false,false,false,false] a2
  let b3 := many [false,false,false,false] b2
  have e2 : four [0,0,6,3] [false,false,false,false] (side [false] [false,false] [false] [false] a2 b2) =
      side [true] [false,true] [true] [false] a3 b3 := by rfl
  let a4 := many [false,false,false,false] a3
  let b4 := many [false,false,false,false] b3
  have e3 : four [5,1,0,0] [false,false,false,false] (side [true] [false,true] [true] [false] a3 b3) =
      side [true] [true] [true] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,false,false,false] (four [0,0,6,3] [false,false,false,false] (four [0,0,16,0] [false,true,false,true] (four [0,5,0,20] [true,true,true,false] (layout false a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

private theorem trace21 (a b : Bits) :
    applyAll masks (controls .filterA true) (layout true a b) =
      layout (nextT .filterA true) (toggles .filterA true true a) (toggles .filterA true false b) := by
  let a1 := largeStep true false (many [true,true,true] a)
  let b1 := largeStep false false (many [true,true,true] b)
  have e0 : four [0,5,0,20] [true,true,true,false] (layout true a b) =
      side [true] [false] [false] [true] a1 b1 := by rfl
  let a2 := many [false,true,false,true] a1
  let b2 := many [false,true,false,true] b1
  have e1 : four [0,0,16,0] [false,true,false,true] (side [true] [false] [false] [true] a1 b1) =
      side [true] [false] [false] [false] a2 b2 := by rfl
  let a3 := many [false,true,false,false] a2
  let b3 := many [false,true,false,false] b2
  have e2 : four [0,0,6,3] [false,true,false,false] (side [true] [false] [false] [false] a2 b2) =
      side [true] [true] [true] [true] a3 b3 := by rfl
  let a4 := many [false,true,false,false] a3
  let b4 := many [false,true,false,false] b3
  have e3 : four [5,1,0,0] [false,true,false,false] (side [true] [true] [true] [true] a3 b3) =
      side [false] [false] [false] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,true,false,false] (four [0,0,6,3] [false,true,false,false] (four [0,0,16,0] [false,true,false,true] (four [0,5,0,20] [true,true,true,false] (layout true a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

private theorem trace30 (a b : Bits) :
    applyAll masks (controls .filterB false) (layout false a b) =
      layout (nextT .filterB false) (toggles .filterB false true a) (toggles .filterB false false b) := by
  let a1 := largeStep false false (many [false,true,false] a)
  let b1 := largeStep true false (many [false,true,false] b)
  have e0 : four [0,5,0,20] [false,true,false,true] (layout false a b) =
      side [false] [true] [true] [false] a1 b1 := by rfl
  let a2 := many [true,true,false,true] a1
  let b2 := many [true,true,false,true] b1
  have e1 : four [0,0,16,0] [true,true,false,true] (side [false] [true] [true] [false] a1 b1) =
      side [true] [false] [false] [false] a2 b2 := by rfl
  let a3 := many [true,false,false,false] a2
  let b3 := many [true,false,false,false] b2
  have e2 : four [0,0,6,3] [true,false,false,false] (side [true] [false] [false] [false] a2 b2) =
      side [true] [true] [true] [true] a3 b3 := by rfl
  let a4 := many [false,false,true,false] a3
  let b4 := many [false,false,true,false] b3
  have e3 : four [5,1,0,0] [false,false,true,false] (side [true] [true] [true] [true] a3 b3) =
      side [false] [false] [false] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,false,true,false] (four [0,0,6,3] [true,false,false,false] (four [0,0,16,0] [true,true,false,true] (four [0,5,0,20] [false,true,false,true] (layout false a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

private theorem trace31 (a b : Bits) :
    applyAll masks (controls .filterB true) (layout true a b) =
      layout (nextT .filterB true) (toggles .filterB true true a) (toggles .filterB true false b) := by
  let a1 := largeStep false false (many [false,true,false] a)
  let b1 := largeStep true false (many [false,true,false] b)
  have e0 : four [0,5,0,20] [false,true,false,true] (layout true a b) =
      side [true] [true,true] [true] [false] a1 b1 := by rfl
  let a2 := many [true,true,false,true] a1
  let b2 := many [true,true,false,true] b1
  have e1 : four [0,0,16,0] [true,true,false,true] (side [true] [true,true] [true] [false] a1 b1) =
      side [false] [false,false] [false] [false] a2 b2 := by rfl
  let a3 := many [true,true,false,false] a2
  let b3 := many [true,true,false,false] b2
  have e2 : four [0,0,6,3] [true,true,false,false] (side [false] [false,false] [false] [false] a2 b2) =
      side [true] [false,true] [true] [false] a3 b3 := by rfl
  let a4 := many [false,true,true,false] a3
  let b4 := many [false,true,true,false] b3
  have e3 : four [5,1,0,0] [false,true,true,false] (side [true] [false,true] [true] [false] a3 b3) =
      side [true] [true] [true] [false] a4 b4 := by rfl
  change (four [5,1,0,0] [false,true,true,false] (four [0,0,6,3] [true,true,false,false] (four [0,0,16,0] [true,true,false,true] (four [0,5,0,20] [false,true,false,true] (layout true a b))))) = _
  rw [e0, e1, e2, e3]
  rfl

theorem symbolically (mode : Request) (t : Bool) (a b : Bits) :
    applyAll masks (controls mode t) (layout t a b) =
      layout (nextT mode t) (toggles mode t true a) (toggles mode t false b) := by
  cases mode <;> cases t
  · exact trace00 a b
  · exact trace01 a b
  · exact trace10 a b
  · exact trace11 a b
  · exact trace20 a b
  · exact trace21 a b
  · exact trace30 a b
  · exact trace31 a b

theorem many_eq (qs v : Bits) (p : Bool) :
    many qs (toggled p v) = toggled (foldX p qs) v := by
  induction qs generalizing p with
  | nil => rfl
  | cons x xs ih => rw [many, Ring.compose, ih, foldX]

@[simp] theorem toggle_id (v : Bits) : toggled false v = v := by simp [toggled]

theorem many_fold (qs v : Bits) : many qs v = toggled (foldX false qs) v := by
  simpa using many_eq qs v false

def zeros : Bits → Nat
  | [] => 0
  | false::xs => zeros xs + 1
  | true::xs => zeros xs

theorem filtered (v : Bits) :
    ones (toggled true v) = List.replicate (zeros v) true := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [ones, toggled, zeros, List.replicate_succ] at ih ⊢ <;> exact ih

def effect (mode : Request) (chooseA : Bool) (v : Bits) : Bits :=
  match mode with
  | .idle => v
  | .grow => duplicate v
  | .filterA => if chooseA then List.replicate (zeros v) true else toggled true v
  | .filterB => if chooseA then v else List.replicate (zeros v) false

theorem beq_request (x y : Request) : (x == y) = decide (x = y) := by
  cases x <;> cases y <;> rfl

theorem large_effect (mode : Request) (t chooseA : Bool) (v : Bits) :
    toggles mode t chooseA v = effect mode chooseA v := by
  unfold toggles
  simp only [many_fold]
  cases mode <;> cases t <;> cases chooseA <;>
    simp [foldX, replaceBank, effect, filtered, Ring.compose, beq_request, reduceCtorEq]
  all_goals simp [toggled]


theorem resize (mode : Request) (t : Bool) (a b v : Bits)
    (hv : Ring.Size (controls mode t ++ v)) :
    play (program masks) (pack (layout t a b) (controls mode t ++ v) (registers false)) =
      pack (layout (nextT mode t) (effect mode true a) (effect mode false b))
        (v ++ List.replicate 16 true) (registers false) := by
  rw [run_all masks _ (by rfl) (layout_high t a b) v hv,
    symbolically, large_effect, large_effect]
  rfl

end Capacity
end SerialTag32
