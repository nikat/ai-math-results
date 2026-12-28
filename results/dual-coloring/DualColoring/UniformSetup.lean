import DualColoring.UniformField

/-!
# A finite program for arithmetic setup

A structured word machine has a read-only input pair of tables and four
scalar parameters. One counted loop writes a fresh pair in address order.
The next iteration swaps the table handles. Expressions are finite trees
of arithmetic and indirect reads. Temporary registers are numbered from
zero in assignment order. There are no callbacks or user prices in Code.

Each binary operation and indirect load writes its result into a temporary.
Literals and register operands are immediate. Copying to a named register
is charged separately. Array outputs use sequential writes into a region
whose length is computed before the inner loop.
-/

namespace DualColoring.Uniform.SetupMachine
open RAM.Word

inductive Expr where
  | lit (x : Nat)
  | index | order | zero | one | param
  | reg (i : Nat)
  | plus (x y : Expr)
  | times (x y : Expr)
  | quot (x y : Expr)
  | rem (x y : Expr)
  | load (mul : Bool) (offset : Expr)

def Expr.eval (W : CodeField) (k : Nat) (a : Array Nat) : Expr → Nat
  | .lit x => x
  | .index => k
  | .order => W.tab.q
  | .zero => W.zero
  | .one => W.one
  | .param => W.d
  | .reg i => a[i]?.getD 0
  | .plus x y => x.eval W k a + y.eval W k a
  | .times x y => x.eval W k a * y.eval W k a
  | .quot x y => x.eval W k a / y.eval W k a
  | .rem x y => x.eval W k a % y.eval W k a
  | .load b e => (table W.tab b)[e.eval W k a]?.getD 0

def Expr.steps : Expr → Nat
  | .plus x y | .times x y | .quot x y | .rem x y => x.steps + y.steps + 1
  | .load _ e => e.steps + 1
  | _ => 0

structure Code where
  initial : CodeField
  target : Expr
  count : Expr
  temps : List Expr
  left : Expr
  right : Expr
  nextQ : Expr
  nextZ : Expr
  nextO : Expr
  nextD : Expr

def Code.pair (p : Code) (W : CodeField) (k : Nat) :=
  let regs := p.temps.foldl (fun a e => a.push (e.eval W k a)) (#[] : Array Nat)
  (p.left.eval W k regs, p.right.eval W k regs)

/-- Two output writes, one index increment, loop test and branch.
Each expression result can use a fresh register. -/
def Code.pairSteps (p : Code) :=
  (p.temps.map (fun e => e.steps+1)).sum + p.left.steps + p.right.steps + 5

/-- Open two output regions, initialize the counter, close the loop,
copy four scalars, swap both handles and release the two old regions. -/
def Code.fixedSteps (p : Code) :=
  p.count.steps + p.nextQ.steps + p.nextZ.steps + p.nextO.steps + p.nextD.steps + 12

def Code.emit (p : Code) (W : CodeField) (buf : Buffer) (k : Nat) : Buffer :=
  let v := p.pair W k
  ⟨buf.add.push v.1, buf.mul.push v.2, buf.ticks + p.pairSteps⟩

def Code.loop (p : Code) (W : CodeField) (size : Nat) :=
  (List.range size).foldl (p.emit W) ⟨#[],#[],0⟩

def Code.level (p : Code) (W : CodeField) : CodeField × Nat :=
  let get := Expr.eval W 0 #[]
  let b := p.loop W (get p.count)
  (⟨⟨get p.nextQ,b.add,b.mul⟩,get p.nextZ,get p.nextO,get p.nextD⟩,
    b.ticks + p.fixedSteps)

/-- Each outer iteration tests fuel, compares the order, branches,
decrements the counter and returns to the loop header. -/
def Code.outer (p : Code) (target : Nat) : Nat → CodeField → CodeField × Nat
  | 0, W => (W,2)
  | fuel+1, W =>
    if W.tab.q < target then
      let a := p.level W
      let b := p.outer target fuel a.1
      (b.1,5 + a.2 + b.2)
    else (W,3)

/-- The startup cost includes the literal data and the target expression. -/
def Code.run (p : Code) (n : Nat) : CodeField × Nat :=
  let target := p.target.eval p.initial n #[]
  let a := p.outer target target p.initial
  (a.1,p.initial.tab.add.size + p.initial.tab.mul.size + 12 + p.target.steps + a.2)

private def pack (x y : Expr) : Expr := .plus y (.times .order x)
private def add (x y : Expr) : Expr := .load false (pack x y)
private def mul (x y : Expr) : Expr := .load true (pack x y)

/-- A single fixed program for every order. The eight named registers
hold q², the row and column, their four components and the shared product. -/
def program : Code where
  initial := seed
  target := .times (.plus .index (.lit 1)) (.lit 128)
  count := .times (.times .order .order) (.times .order .order)
  temps := [.times .order .order,
            .quot .index (.reg 0), .rem .index (.reg 0),
            .quot (.reg 1) .order, .rem (.reg 1) .order,
            .quot (.reg 2) .order, .rem (.reg 2) .order,
            mul (.reg 4) (.reg 6)]
  left := pack (add (.reg 3) (.reg 5)) (add (.reg 4) (.reg 6))
  right := pack (add (mul (.reg 3) (.reg 5)) (mul .param (.reg 7)))
    (add (add (mul (.reg 3) (.reg 6)) (mul (.reg 4) (.reg 5))) (.reg 7))
  nextQ := .times .order .order
  nextZ := pack .zero .zero
  nextO := pack .one .zero
  nextD := pack .zero .param

theorem prices : program.pairSteps = 54 ∧ program.fixedSteps = 22 := by decide

set_option maxRecDepth 4096 in
theorem pair_eq (W : CodeField) (k : Nat) :
    program.pair W k = entry W k := by rfl

theorem loop_eq (W : CodeField) (m : Nat) :
    let x := program.loop W m
    let y := fill W m
    x.add = y.add ∧ x.mul = y.mul ∧ x.ticks = m*54 ∧ y.ticks = 8 + m*64 := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    have a : program.loop W (m+1) = program.emit W (program.loop W m) m := by
      rw [Code.loop,List.range_succ,List.foldl_append]; rfl
    have b : fill W (m+1) = pushPair W (fill W m) m := by
      rw [fill,List.range_succ,List.foldl_append]; rfl
    dsimp only at ih ⊢
    simp only [a,b,Code.emit,pushPair,pair_eq,prices.1,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,
      Nat.succ_mul,Nat.add_assoc,and_self]

theorem level_eq (W : CodeField) :
    (program.level W).1 = (grow W).1 ∧ (program.level W).2 ≤ (grow W).2 := by
  let q := W.tab.q
  let m := (q*q)*(q*q)
  have h := loop_eq W m
  let b := program.loop W m
  change (⟨⟨q*q,b.add,b.mul⟩,address q W.zero W.zero,address q W.one W.zero,
    address q W.zero W.d⟩ : CodeField) = (grow W).1 ∧
    b.ticks + program.fixedSteps ≤ (fill W m).ticks + 16
  dsimp only [b]
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2,prices.2]
  exact ⟨rfl,by omega⟩

theorem outer_eq (t fuel : Nat) (W : CodeField) :
    (program.outer t fuel W).1 = (climb t fuel W).1 ∧
    (program.outer t fuel W).2 ≤ (climb t fuel W).2 := by
  induction fuel generalizing W with
  | zero => exact ⟨rfl,show 2 ≤ 8 by decide⟩
  | succ fuel ih =>
    rw [Code.outer,climb]
    split
    · simp only [(level_eq W).1]
      exact ⟨(ih _).1,Nat.add_le_add (Nat.add_le_add (show 5 ≤ 8 by decide) (level_eq W).2)
        (ih _).2⟩
    · exact ⟨rfl,show 3 ≤ 8 by decide⟩

theorem run_eq (n : Nat) :
    (program.run n).1 = (generate n).1 ∧ (program.run n).2 ≤ (generate n).2 := by
  let m := (n+1)*128
  have h := outer_eq m m seed
  exact ⟨h.1,Nat.add_le_add (show 22 ≤ 32 by decide) h.2⟩

/-- A reverse comparison lets the compact implementation keep its
previous factor of sixteen after switching to the smaller setup charge. -/
private theorem level_lower (W : CodeField) :
    (grow W).2 ≤ 4 * (program.level W).2 := by
  let m := (W.tab.q*W.tab.q)*(W.tab.q*W.tab.q)
  have h := loop_eq W m
  change (fill W m).ticks + 16 ≤ 4*((program.loop W m).ticks + program.fixedSteps)
  rw [h.2.2.1,h.2.2.2,prices.2]
  omega

private theorem outer_lower (t fuel : Nat) (W : CodeField) :
    (climb t fuel W).2 ≤ 4 * (program.outer t fuel W).2 := by
  induction fuel generalizing W with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [Code.outer,climb]
    split
    · simp only [(level_eq W).1]
      have := level_lower W
      have := ih (grow W).1
      omega
    · exact show 8 ≤ 4*3 by decide

theorem lower (n : Nat) :
    (generate n).2 ≤ 4 * (program.run n).2 := by
  let m := (n+1)*128
  have := outer_lower m m seed
  change 32 + (climb m m seed).2 ≤ 4 * (22 + (program.outer m m seed).2)
  omega

theorem setup (n : Nat) :
    (program.run n).1 = represent (Binary.sampleField n) ∧
    (program.run n).2 ≤ 2^35*(n+1)^4 :=
  ⟨(run_eq n).1.trans (generate_eq n),Nat.le_trans (run_eq n).2 (generate_bound n)⟩

end DualColoring.Uniform.SetupMachine
