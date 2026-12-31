import DualColoring.BoundedHeapBus

/-!
# A fixed memory access budget per transition

Fix all registers and the control stack and let the entire physical
memory vary. A transition can issue one cell query and return up to
four cell writes and the new registers, using just the query answer.
This bounds scalar reads by three and writes by twelve, including when
the queried cell is overwritten. No well-formedness assumption is needed.
-/

namespace DualColoring.Uniform.Bounded.VM.Scalar
open Heap (Raw Handle wrap zero)
variable {w : Nat}

inductive Writes (w : Nat) where
  | none
  | one (p : Word w) (x : Handle w)
  | two (p : Word w) (x y : Handle w)
  | four (p : Word w) (x y : Handle w) (q : Word w) (z t : Handle w)

def Writes.apply (M : Raw w) : Writes w → Raw w
  | .none => M
  | .one p x => Raw.save M p x
  | .two p x y => Raw.save (Raw.save M p x) (wrap w (p.val+1)) y
  | .four p x y q z t =>
    let N := Raw.save (Raw.save M p x) (wrap w (p.val+1)) y
    Raw.save (Raw.save N q z) (wrap w (q.val+1)) t

/-- Control and all registers other than memory. -/
inductive Regs (w : Nat) where
  | enter {b} (p : Word w) (c : Code b) (s : Handle w) (r : Stack w)
  | ret (p : Word w) (v : Handle w) (r : Stack w)
  | loop {b} (p : Word w) (a : Feed w) (f : Code b) (s : Handle w)
      (i : Word w) (v : Handle w) (r : Stack w)
  | decode (p : Word w) (x : Heap.Decoder w) (r : Stack w)

def Regs.load (M : Raw w) : Regs w → State w
  | .enter p c s r => .enter ⟨M,p⟩ c s r
  | .ret p v r => .ret ⟨M,p⟩ v r
  | .loop p a f s i v r => .loop ⟨M,p⟩ a f s i v r
  | .decode p x r => .decode ⟨M,p⟩ x r

structure Plan (w : Nat) where
  query : Word w
  reply : Handle w → Writes w × Regs w

def Plan.run (P : Plan w) (M : Raw w) : State w :=
  let r := P.reply ((Raw.load M P.query).getD (zero w))
  Regs.load (Writes.apply M r.1) r.2

def Plan.const (a : Writes w) (r : Regs w) : Plan w := ⟨0,fun _ => (a,r)⟩

private def pairPlan {b} (p : Word w) (f : Code b) (x y : Handle w) (r : Stack w) :
    Plan w :=
  .const (.two p x y) (.enter (wrap w (p.val+2)) f (.pair p) r)

private def opPlan (p : Word w) (x y z : Handle w) (r : Stack w) :
    Machine.Op → Plan w
  | .pair => .const (.two p x y) (.ret (wrap w (p.val+2)) (.pair p) r)
  | .fst => match x with
    | .pair q => ⟨q,fun h => (.none,.ret p h r)⟩
    | _ => .const .none (.ret p (zero w) r)
  | .snd => match x with
    | .pair q => ⟨wrap w (q.val+1),fun h => (.none,.ret p h r)⟩
    | _ => .const .none (.ret p (zero w) r)
  | .get => ⟨x.base+y.n,fun h => (.none,.ret p (if y.n < x.len then h else z) r)⟩
  | op => .const .none (.ret p (Heap.eval (Heap.reset w) x y z op).2 r)

private theorem opPlan_spec (n k p : Word w) (x y z : Handle w) (r : Stack w)
    (op : Machine.Op) (M : Raw w) :
    (opPlan p x y z r op).run M = next n k (.ret ⟨M,p⟩ z (.third op x y :: r)) := by
  cases op with
  | fst | snd => cases x <;> rfl
  | _ => rfl

def plan (n k : Word w) : Regs w → Plan w
  | .enter p .arg s r => .const .none (.ret p s r)
  | .enter p (.lit i) _ r => .const .none (.ret p (.num (Word.ofNat w i)) r)
  | .enter p (.bound d) _ r => .const .none (.ret p (.num (Word.cap n d)) r)
  | .enter p (.calc o x y z) s r => .const .none (.enter p x s (.first o y z s :: r))
  | .enter p (.up c) s r => .const .none (.enter p c s r)
  | .enter p (.use x f) s r => .const .none (.enter p x s (.applyTo f :: r))
  | .enter p (.save x f) s r => .const .none (.enter p x s (.saveIn f s :: r))
  | .enter p (.build d a f) s r => .const .none (.enter p a s (.start true d f s :: r))
  | .enter p (.map d a f) s r => .const .none (.enter p a s (.start false d f s :: r))
  | .enter p (.fold d a z f) s r => .const .none (.enter p a s (.seedOf d z f s :: r))
  | .enter p (.dense t f) s r => .const .none (.enter p t s (.dense f s :: r))
  | .ret p v [] => .const .none (.ret p v [])
  | .ret p x (.first o y z s :: r) => .const .none (.enter p y s (.second o x z s :: r))
  | .ret p y (.second o x z s :: r) => .const .none (.enter p z s (.third o x y :: r))
  | .ret p z (.third o x y :: r) => opPlan p x y z r o
  | .ret p v (.applyTo f :: r) => .const .none (.enter p f v r)
  | .ret p v (.saveIn f s :: r) => pairPlan p f s v r
  | .ret p v (.start b d f s :: r) =>
    let m := least (if b then v.n else v.len) (Word.cap n d)
    .const .none (.loop (p+m) (if b then .indices else .data v) f s m (.vec (p+m) 0) r)
  | .ret p a (.seedOf d z f s :: r) => .const .none (.enter p z s (.seeded d a f s :: r))
  | .ret p v (.seeded d a f s :: r) =>
    .const .none (.loop p (.reduce a) f s (least a.len (Word.cap n d)) v r)
  | .ret p t (.dense f s :: r) =>
    let u := least t.n k
    let m := Word.satPow u
    .const .none (.loop (p+m) (.bits u) f s m (.vec (p+m) 0) r)
  | .ret p y (.decoded t i f s v :: r) => pairPlan p f s y (.resume (.bits t) f s i v :: r)
  | .ret p y (.resume a f s i v :: r) =>
    match a with
    | .reduce _ => .const .none (.loop p a f s i y r)
    | _ =>
      let q := wrap w (v.base.val-1)
      .const (.one q y) (.loop p a f s i (.vec q (wrap w (v.len.val+1))) r)
  | .loop p a f s m v r =>
    if m = 0 then .const .none (.ret p v r) else
    let i := Word.minus m (Word.ofNat w 1)
    let tail := Frame.resume a f s i v :: r
    let q := wrap w (p.val+2)
    match a with
    | .indices => pairPlan p f s (.num i) tail
    | .data x => ⟨x.base+i,fun h =>
        (.two p s (if i < x.len then h else zero w), .enter q f (.pair p) tail)⟩
    | .reduce x => ⟨x.base+i,fun h =>
        (.four p (if i < x.len then h else zero w) v q s (.pair p),
         .enter (wrap w (q.val+2)) f (.pair q) tail)⟩
    | .bits t =>
      .const .none (.decode (p+t) ⟨t,i,0,.vec (p+t) 0⟩ (.decoded t i f s v :: r))
  | .decode p x r =>
    if x.j < x.t then
      let j := x.j + 1
      if Word.rem x.i (Word.satPow j) < Word.satPow x.j then
        .const .none (.decode p ⟨x.t, x.i, j, x.buf⟩ r)
      else
        let q := wrap w (x.buf.base.val-1)
        .const (.one q (.num x.j)) (.decode p
          ⟨x.t,x.i,j,.vec q (wrap w (x.buf.len.val+1))⟩ r)
    else .const .none (.ret p x.buf r)

theorem plan_spec (n k : Word w) (r : Regs w) (M : Raw w) :
    (plan n k r).run M = next n k (Regs.load M r) := by
  cases r with
  | enter p c x r => cases c <;> rfl
  | ret p v r =>
    cases r with
    | nil => rfl
    | cons f r =>
      cases f with
      | third op x y => exact opPlan_spec n k p x y v r op M
      | resume a => cases a <;> rfl
      | _ => rfl
  | loop p a f s m v r =>
    by_cases hi : m=0 <;> cases a <;> simp only [plan.eq_def,Regs.load,next.eq_def,hi,↓reduceIte] <;> rfl
  | decode p x r =>
    simp only [plan.eq_def,Regs.load,next.eq_def,decodeStep]
    split
    · split <;> rfl
    · rfl

def State.regs : State w → Regs w
  | .enter S c x r => .enter S.top c x r
  | .ret S v r => .ret S.top v r
  | .loop S a f s i v r => .loop S.top a f s i v r
  | .decode S x r => .decode S.top x r

def State.raw : State w → Raw w
  | .enter S .. | .ret S .. | .loop S .. | .decode S .. => S.raw

theorem regs_load (s : State w) : Regs.load s.raw s.regs = s := by cases s <;> rfl

/-- The `plan` phase has access to registers only. The sole interaction
with data memory per iteration is a `Plan.run`. -/
def drive (n k : Word w) : Nat → State w → State w
  | 0, s => s
  | j+1, s => drive n k j ((plan n k s.regs).run s.raw)

theorem drive_eq (n k : Word w) (j : Nat) (s : State w) :
    drive n k j s = execute n k j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [drive,plan_spec,regs_load,ih,execute]

theorem drive_ret {n k : Word w} {j : Nat} {S T : Heap.Store w} {x y : Handle w}
    {b : Bool} {c : Code b} {r : Stack w}
    (h : VM.execute n k j (.enter S c x r) = .ret T y r) :
    ∃ M, drive n k j (.enter (input S) c x r) = .ret M y r ∧ M.view = T := by
  simp only [drive_eq]
  exact run_ret h

end DualColoring.Uniform.Bounded.VM.Scalar
