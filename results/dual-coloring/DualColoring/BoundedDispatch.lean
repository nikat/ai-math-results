import DualColoring.BoundedControl
import DualColoring.BoundedHeapBus

/-!
# Expanding the static caps into word operations

A block is the finite instruction sequence at one dispatch label.
Its continuation arguments describe wiring between fixed registers.
One expanded step dispatches a label or executes one gate. In
particular the gate set has no power with a variable base and no loop.
A cap with literal exponent d is compiled to d guarded adds and d
guarded products. The remaining instructions need at most six steps
each, including dispatch and the single-bit decoder.

The memory gates access the scalar storage in BoundedHeapBus. A pair
writes two adjacent handles. A prepend writes one. A reservation
advances a pointer. The finite scalar opcode in BoundedHeapEval
performs at most one handle lookup or one pair construction.
-/
namespace DualColoring.Uniform.Bounded.VM.Scalar.Expanded
open Machine (Op)
open Heap (Handle zero)

variable {w : Nat} {b : Bool}

inductive Gate (w : Nat) : Type → Type where
  | add (x y : Word w) : Gate w (Word w)
  | mul (x y : Word w) : Gate w (Word w)
  | sub (x y : Word w) : Gate w (Word w)
  | inc (x : Word w) : Gate w (Word w)
  | rem (x y : Word w) : Gate w (Word w)
  | pow2 (x : Word w) : Gate w (Word w)
  | smaller (x y : Word w) : Gate w (Word w)
  | load (S : Memory w) (x : Handle w) (i : Word w) : Gate w (Handle w)
  | alloc (S : Memory w) (n : Word w) : Gate w (Memory w × Handle w)
  | pair (S : Memory w) (x y : Handle w) : Gate w (Memory w × Handle w)
  | push (S : Memory w) (x y : Handle w) : Gate w (Memory w × Handle w)
  | scalar (S : Memory w) (x y z : Handle w) (o : Op) : Gate w (Memory w × Handle w)

def Gate.run : {α : Type} → Gate w α → α
  | _, .add x y => x.satAdd y
  | _, .mul x y => x.satMul y
  | _, .sub x y => x.minus y
  | _, .inc x => x + 1
  | _, .rem x y => x.rem y
  | _, .pow2 x => x.satPow
  | _, .smaller x y => least x y
  | _, .load S x i => get S x i (zero w)
  | _, .alloc S n => reserve S n
  | _, .pair S x y => mkPair S x y
  | _, .push S x y => prepend S x y
  | _, .scalar S x y z o => eval S x y z o

inductive Block (w : Nat) : Type 1 where
  | done (s : State w)
  | issue {α : Type} (g : Gate w α) (f : α → Block w)

def Block.result : Block w → State w
  | .done s => s
  | .issue g f => (f g.run).result

/-- Count the dispatch and the gates along the actual branch. -/
def Block.ticks : Block w → Nat
  | .done _ => 1
  | .issue g f => (f g.run).ticks + 1

def cap (n : Word w) : Nat → (Word w → Block w) → Block w
  | 0, f => f 1
  | d+1, f => cap n d fun x =>
    .issue (.add n (Word.ofNat w 2)) fun y => .issue (.mul x y) f

theorem cap_result (n : Word w) (d : Nat) (f : Word w → Block w) :
    (cap n d f).result = (f (Word.cap n d)).result := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => rw [cap,ih]; rfl

theorem cap_ticks (n : Word w) (d : Nat) (f : Word w → Block w) :
    (cap n d f).ticks = (f (Word.cap n d)).ticks + 2*d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [cap,ih,Block.ticks,Block.ticks]
    simp only [Gate.run,Word.cap]
    omega

def dispatch (n k : Word w) : State w → Block w
  | .enter S .arg s r => .done (.ret S s r)
  | .enter S (.lit i) _ r => .done (.ret S (.num (Word.ofNat w i)) r)
  | .enter S (.bound d) _ r => cap n d fun m => .done (.ret S (.num m) r)
  | .enter S (.calc o x y z) s r => .done (.enter S x s (.first o y z s :: r))
  | .enter S (.up c) s r => .done (.enter S c s r)
  | .enter S (.use x f) s r => .done (.enter S x s (.applyTo f :: r))
  | .enter S (.save x f) s r => .done (.enter S x s (.saveIn f s :: r))
  | .enter S (.build d a f) s r => .done (.enter S a s (.start true d f s :: r))
  | .enter S (.map d a f) s r => .done (.enter S a s (.start false d f s :: r))
  | .enter S (.fold d a z f) s r => .done (.enter S a s (.seedOf d z f s :: r))
  | .enter S (.dense t f) s r => .done (.enter S t s (.dense f s :: r))
  | .ret S v [] => .done (.ret S v [])
  | .ret S x (.first o y z s :: r) => .done (.enter S y s (.second o x z s :: r))
  | .ret S y (.second o x z s :: r) => .done (.enter S z s (.third o x y :: r))
  | .ret S z (.third o x y :: r) =>
    .issue (.scalar S x y z o) fun p => .done (.ret p.1 p.2 r)
  | .ret S v (.applyTo f :: r) => .done (.enter S f v r)
  | .ret S v (.saveIn f s :: r) =>
    .issue (.pair S s v) fun p => .done (.enter p.1 f p.2 r)
  | .ret S v (.start b d f s :: r) =>
    cap n d fun z =>
    .issue (.smaller (if b then v.n else v.len) z) fun m =>
    .issue (.alloc S m) fun p =>
    .done (.loop p.1 (if b then .indices else .data v) f s m p.2 r)
  | .ret S a (.seedOf d z f s :: r) => .done (.enter S z s (.seeded d a f s :: r))
  | .ret S v (.seeded d a f s :: r) =>
    cap n d fun z =>
    .issue (.smaller a.len z) fun m => .done (.loop S (.reduce a) f s m v r)
  | .ret S t (.dense f s :: r) =>
    .issue (.smaller t.n k) fun u =>
    .issue (.pow2 u) fun m =>
    .issue (.alloc S m) fun p =>
    .done (.loop p.1 (.bits u) f s m p.2 r)
  | .ret S y (.decoded t i f s v :: r) =>
    .issue (.pair S s y) fun p => .done (.enter p.1 f p.2 (.resume (.bits t) f s i v :: r))
  | .ret S y (.resume a f s i v :: r) =>
    match a with
    | .reduce _ => .done (.loop S a f s i y r)
    | _ => .issue (.push S v y) fun p => .done (.loop p.1 a f s i p.2 r)
  | .loop S a f s m v r =>
    if m = 0 then .done (.ret S v r) else
    .issue (.sub m (Word.ofNat w 1)) fun i =>
    let tail := Frame.resume a f s i v :: r
    match a with
    | .indices =>
      .issue (.pair S s (.num i)) fun p => .done (.enter p.1 f p.2 tail)
    | .data x =>
      .issue (.load S x i) fun y =>
      .issue (.pair S s y) fun p => .done (.enter p.1 f p.2 tail)
    | .reduce x =>
      .issue (.load S x i) fun y =>
      .issue (.pair S y v) fun q =>
      .issue (.pair q.1 s q.2) fun p => .done (.enter p.1 f p.2 tail)
    | .bits t =>
      .issue (.alloc S t) fun p =>
      .done (.decode p.1 ⟨t,i,0,p.2⟩ (.decoded t i f s v :: r))
  | .decode S x r =>
    if x.j < x.t then
      .issue (.inc x.j) fun u =>
      .issue (.pow2 u) fun a =>
      .issue (.rem x.i a) fun m =>
      .issue (.pow2 x.j) fun b =>
      if m < b then .done (.decode S ⟨x.t,x.i,u,x.buf⟩ r)
      else .issue (.push S x.buf (.num x.j)) fun p =>
        .done (.decode p.1 ⟨x.t,x.i,u,p.2⟩ r)
    else .done (.ret S x.buf r)

def degree : State w → Nat
  | .enter _ (.bound d) _ _ => d
  | .ret _ _ (.start _ d _ _ :: _)
  | .ret _ _ (.seeded d _ _ _ :: _) => d
  | _ => 0

theorem degree_le (s : State w) {c : Code b} (sub : s.view.items ⊆ rom c) :
    degree s ≤ staticBound c := by
  have bound (d : Nat) (mem : Item.exponent d ∈ s.view.items) : d ≤ staticBound c :=
    Nat.le_trans (item_le (sub mem)) (Nat.le_max_right _ _)
  cases s with
  | enter _ c _ _ =>
    cases c with
    | bound d => exact bound d (by simp [State.view,VM.State.items,rom])
    | _ => exact Nat.zero_le _
  | ret _ _ r =>
    cases r with
    | nil => exact Nat.zero_le _
    | cons f r =>
      cases f with
      | start _ d _ _ | seeded d _ _ _ => exact bound d (by simp [State.view,VM.State.items,Frame.items])
      | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

theorem dispatch_spec (n k : Word w) (s : State w) :
    (dispatch n k s).result = Scalar.next n k s ∧
    (dispatch n k s).ticks ≤ 2*degree s+6 := by
  cases s
  case' enter _ c _ _ => cases c
  case' ret _ _ r =>
    cases r
    case' cons f _ =>
      cases f
      case' resume a _ _ _ _ => cases a
  case' loop _ a _ _ i _ _ =>
    by_cases hi : i=0 <;> cases a <;> simp only [dispatch.eq_def,Scalar.next.eq_def,hi,↓reduceIte]
  case decode =>
    simp only [dispatch,Scalar.next,degree,decodeStep]
    split
    · simp only [Block.result,Block.ticks,Gate.run]
      split <;> rename_i h <;> (first | erw [ite_eq_left h] | erw [ite_eq_right h]) <;>
        exact ⟨rfl,by simp only [Block.ticks]; decide⟩
    · exact ⟨rfl,by simp only [Block.ticks]; decide⟩
  all_goals
    simp only [dispatch,Scalar.next,Block.result,Block.ticks,degree,cap_result,cap_ticks]
    exact ⟨by first | trivial | rfl,by omega⟩

/-- Dispatch or execute exactly one gate. -/
def next (n k : Word w) : Block w → Block w
  | .done s => dispatch n k s
  | .issue g f => f g.run

def execute (n k : Word w) : Nat → Block w → Block w
  | 0, p => p
  | j+1, p => execute n k j (next n k p)

private theorem execute_add (n k : Word w) (i j : Nat) (p : Block w) :
    execute n k (i+j) p = execute n k j (execute n k i p) := by
  induction i generalizing p with
  | zero => rw [Nat.zero_add,execute]
  | succ i ih => rw [Nat.succ_add,execute,execute,ih]

private theorem finish_block (n k : Word w) (p u : Block w) (h : next n k u = p) :
    execute n k p.ticks u = .done p.result := by
  induction p generalizing u with
  | done s => rw [Block.ticks,execute,h]; rfl
  | issue g f ih =>
    rw [Block.ticks,execute,h]
    exact ih g.run _ rfl

theorem one_step (n k : Word w) (s : State w) :
    execute n k (dispatch n k s).ticks (.done s) = .done (Scalar.next n k s) := by
  rw [← (dispatch_spec n k s).1]
  exact finish_block _ _ _ _ rfl

def overhead (c : Code b) : Nat := 2*staticBound c + 6

/-- Every prefix of the original execution is reproduced by the expanded
instructions, with a constant factor fixed by the original code. -/
theorem simulate (n k : Word w) (j : Nat) (S : Memory w) (c : Code b) (x : Handle w) :
    let s := State.enter S c x []
    ∃ i, i ≤ j*overhead c ∧ execute n k i (.done s) = .done (Scalar.execute n k j s) := by
  let s := State.enter S c x []
  induction j with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ j ih =>
    obtain ⟨i,le,eq⟩ := ih
    let t := Scalar.execute n k j s
    have sub : t.view.items ⊆ rom c := by
      unfold t
      rw [Scalar.execute_view]
      exact (control n k j S.view c x).2
    have bound : (dispatch n k t).ticks ≤ overhead c := by
      have h := (dispatch_spec n k t).2
      have d := degree_le t sub
      unfold overhead
      omega
    refine ⟨i+(dispatch n k t).ticks,?_,?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add le bound
    · rw [execute_add,eq]
      have succ (t : State w) : ∀ m,
          Scalar.execute n k (m+1) t = Scalar.next n k (Scalar.execute n k m t) := by
        intro m
        induction m generalizing t with
        | zero => rfl
        | succ m ih => exact ih _
      rw [succ]
      exact one_step n k t

/-- Propagate a previously proved runtime budget to the smaller steps.
After termination no extra work is needed to observe the final handle. -/
theorem finish {n k : Word w} {j : Nat} {S T : Memory w}
    {c : Code b} {x y : Handle w}
    (h : Scalar.execute n k j (.enter S c x []) = .ret T y []) :
    execute n k (j*overhead c) (.done (.enter S c x [])) = .done (.ret T y []) := by
  obtain ⟨i,le,eq⟩ := simulate n k j S c x
  rw [h] at eq
  obtain ⟨extra,he⟩ := Nat.exists_eq_add_of_le le
  rw [he,execute_add,eq]
  clear he
  induction extra with
  | zero => rfl
  | succ a ih => exact ih

end DualColoring.Uniform.Bounded.VM.Scalar.Expanded
