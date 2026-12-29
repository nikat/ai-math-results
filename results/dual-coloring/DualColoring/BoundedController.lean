import DualColoring.BoundedLog

/-!
# First-order control for the finite word machine

The two extra word registers hold either a countdown and product or
a dividend and bit count. During each arithmetic loop the original
dispatch state is frozen. The last transition plugs the computed word
into the pending instruction. There are no function-valued continuations
and no log or polynomial power operation in this transition function.
-/

namespace DualColoring.Uniform.Bounded.VM.Scalar.Controller
open Heap (Handle zero)
open Machine (Op)

inductive Mode (w : Nat) where
  | ready
  | power (count acc : Word w)
  | divide (r : Word.LogRegs w)

structure Config (w : Nat) where
  core : Scalar.State w
  mode : Mode w

variable {w : Nat}

def fixedEval (result : Word w) (S : Memory w) (x y z : Handle w) : Op → Memory w × Handle w
  | .log => (S,.num result)
  | op => Scalar.eval S x y z op

/-- Use the completed result for a logarithm or cap. All other cases
perform the ordinary first-order instruction without reading it. -/
def commit (k result : Word w) : State w → State w
  | .enter S .arg s r => .ret S s r
  | .enter S (.lit i) _ r => .ret S (.num (Word.ofNat w i)) r
  | .enter S (.bound _) _ r => .ret S (.num result) r
  | .enter S (.calc o x y z) s r => .enter S x s (.first o y z s :: r)
  | .enter S (.up c) s r => .enter S c s r
  | .enter S (.use x f) s r => .enter S x s (.applyTo f :: r)
  | .enter S (.save x f) s r => .enter S x s (.saveIn f s :: r)
  | .enter S (.build d a f) s r => .enter S a s (.start true d f s :: r)
  | .enter S (.map d a f) s r => .enter S a s (.start false d f s :: r)
  | .enter S (.fold d a z f) s r => .enter S a s (.seedOf d z f s :: r)
  | .enter S (.dense t f) s r => .enter S t s (.dense f s :: r)
  | .ret S v [] => .ret S v []
  | .ret S x (.first o y z s :: r) => .enter S y s (.second o x z s :: r)
  | .ret S y (.second o x z s :: r) => .enter S z s (.third o x y :: r)
  | .ret S z (.third o x y :: r) =>
    let p := fixedEval result S x y z o
    .ret p.1 p.2 r
  | .ret S v (.applyTo f :: r) => .enter S f v r
  | .ret S v (.saveIn f s :: r) =>
    let p := mkPair S s v
    .enter p.1 f p.2 r
  | .ret S v (.start b _ f s :: r) =>
    let m := least (if b then v.n else v.len) result
    let p := reserve S m
    .loop p.1 (if b then .indices else .data v) f s m p.2 r
  | .ret S a (.seedOf d z f s :: r) => .enter S z s (.seeded d a f s :: r)
  | .ret S v (.seeded _ a f s :: r) =>
    .loop S (.reduce a) f s (least a.len result) v r
  | .ret S t (.dense f s :: r) =>
    let u := least t.n k
    let m := Word.satPow u
    let p := reserve S m
    .loop p.1 (.bits u) f s m p.2 r
  | .ret S y (.decoded t i f s v :: r) =>
    let p := mkPair S s y
    .enter p.1 f p.2 (.resume (.bits t) f s i v :: r)
  | .ret S y (.resume a f s i v :: r) =>
    match a with
    | .reduce _ => .loop S a f s i y r
    | _ =>
      let p := prepend S v y
      .loop p.1 a f s i p.2 r
  | .loop S a f s m v r =>
    if m = 0 then .ret S v r else
    let i := Word.minus m (Word.ofNat w 1)
    let tail := Frame.resume a f s i v :: r
    match a with
    | .indices =>
      let p := mkPair S s (.num i)
      .enter p.1 f p.2 tail
    | .data x =>
      let p := mkPair S s (get S x i (zero w))
      .enter p.1 f p.2 tail
    | .reduce x =>
      let q := mkPair S (get S x i (zero w)) v
      let p := mkPair q.1 s q.2
      .enter p.1 f p.2 tail
    | .bits t =>
      let p := beginDecode S t i
      .decode p.1 p.2 (.decoded t i f s v :: r)
  | .decode S x r =>
    match decodeStep S x with
    | .inl (T,y) => .decode T y r
    | .inr (T,y) => .ret T y r

def start (k : Word w) (s : Scalar.State w) : Config w :=
  match s with
  | .enter _ (.bound d) _ _
  | .ret _ _ (.start _ d _ _ :: _)
  | .ret _ _ (.seeded d _ _ _ :: _) => ⟨s,.power (Word.ofNat w d) 1⟩
  | .ret _ _ (.third .log x _ :: _) => ⟨s,.divide ⟨x.n,0⟩⟩
  | _ => ⟨commit k 0 s,.ready⟩

def next (n k : Word w) : Config w → Config w
  | ⟨s,.ready⟩ => start k s
  | ⟨s,.power count acc⟩ =>
    if count = 0 then ⟨commit k acc s,.ready⟩ else
      ⟨s,.power (Word.minus count (Word.ofNat w 1))
        (Word.satMul acc (Word.satAdd n (Word.ofNat w 2)))⟩
  | ⟨s,.divide r⟩ =>
    match Word.logStep r with
    | .inl q => ⟨s,.divide q⟩
    | .inr z => ⟨commit k z s,.ready⟩

def execute (n k : Word w) : Nat → Config w → Config w
  | 0, s => s
  | j+1, s => execute n k j (next n k s)

private def Holds (n k : Word w) (s : Scalar.State w) (a : Mode w)
    (i : Nat) (t : Scalar.State w) : Prop :=
  execute n k i ⟨s,a⟩ = ⟨t,.ready⟩ ∧
    ∀ j, j < i → (execute n k j ⟨s,a⟩).core = s

variable {n k : Word w} {s t : Scalar.State w} {a b : Mode w} {i : Nat}

private theorem once (e : next n k ⟨s,a⟩ = ⟨t,.ready⟩) :
    Holds n k s a 1 t :=
  ⟨e, fun j hj => by have : j = 0 := by omega
                     subst j
                     rfl⟩

private theorem Holds.before (h : Holds n k s b i t) (e : next n k ⟨s,a⟩ = ⟨s,b⟩) :
    Holds n k s a (i+1) t := by
  refine ⟨by rw [execute,e,h.1],?_⟩
  intro j hj
  cases j with
  | zero => rfl
  | succ j =>
    rw [execute,e]
    exact h.2 j (Nat.lt_of_succ_lt_succ hj)

/-- The product already contains p factors. The remaining number of
factors is the value in the countdown register. -/
private theorem power_steps (n k : Word w) (s : Scalar.State w)
    (count : Word w) (p : Nat) :
    Holds n k s (.power count (Word.cap n p)) (count.val+1)
      (commit k (Word.cap n (p + count.val)) s) := by
  generalize e : count.val = j
  induction j generalizing count p with
  | zero =>
    have : count = 0 := Fin.ext e
    subst count
    exact once (by rw [next,if_pos rfl,Nat.add_zero])
  | succ j ih =>
    have ne : count ≠ 0 := by intro eq; rw [eq] at e; contradiction
    let q := Word.minus count (Word.ofNat w 1)
    have hq : q.val = j := by
      unfold q
      rw [Word.minus_val,Word.ofNat_val]
      omega
    rw [show p + (j+1) = p+1 + j by omega]
    exact (ih q (p+1) hq).before (by rw [next,if_neg ne,Word.cap])

private theorem division_steps (n k : Word w) (s : Scalar.State w)
    {r : Word.LogRegs w} {z : Word w} (trace : Word.LogTrace r z i) :
    Holds n k s (.divide r) i (commit k z s) := by
  induction trace with
  | stop e => exact once (by rw [next,e])
  | more e _ ih => exact ih.before (by rw [next,e])

private def Refines (n k : Word w) (s : Scalar.State w) : Prop :=
  ∃ i, 0 < i ∧ i ≤ Expanded.degree s + w + 3 ∧
    Holds n k s .ready i (Scalar.next n k s)

private theorem direct_case (e : start k s = ⟨Scalar.next n k s,.ready⟩) :
    Refines n k s :=
  ⟨1, Nat.zero_lt_one, by omega, once e⟩

private theorem power_case (hw : Expanded.degree s < 2^w)
    (e : start k s = ⟨s,.power (Word.ofNat w (Expanded.degree s)) 1⟩)
    (out : commit k (Word.cap n (Expanded.degree s)) s = Scalar.next n k s) :
    Refines n k s := by
  have h := power_steps n k s (Word.ofNat w (Expanded.degree s)) 0
  rw [Word.ofNat_val_of_le _ _ (by omega),Nat.zero_add,Word.cap,out] at h
  exact ⟨_,Nat.succ_pos _,by omega,h.before e⟩

private theorem log_case (x : Word w)
    (e : start k s = ⟨s,.divide ⟨x,0⟩⟩)
    (out : commit k (Word.log x) s = Scalar.next n k s) :
    Refines n k s := by
  obtain ⟨trace,le⟩ := Word.log_trace x
  have h := division_steps n k s trace
  rw [out] at h
  exact ⟨_,Nat.succ_pos _,by omega,h.before e⟩

/-- Every dispatch takes a positive, bounded number of transitions.
Until the final transition the entire scalar state, including memory,
program labels and stack, stays unchanged. -/
theorem one_step (n k : Word w) (s : Scalar.State w) (hw : Expanded.degree s < 2^w) :
    ∃ i, 0 < i ∧ i ≤ Expanded.degree s + w + 3 ∧
      execute n k i ⟨s,.ready⟩ = ⟨Scalar.next n k s,.ready⟩ ∧
      ∀ j, j < i → (execute n k j ⟨s,.ready⟩).core = s := by
  change Refines n k s
  cases s with
  | enter _ c _ _ =>
    cases c with
    | bound => exact power_case hw rfl rfl
    | _ => exact direct_case rfl
  | ret _ _ r =>
    cases r with
    | nil => exact direct_case rfl
    | cons fr _ =>
      cases fr with
      | start | seeded => exact power_case hw rfl rfl
      | third op x _ =>
        cases op with
        | log => exact log_case x.n rfl rfl
        | _ => exact direct_case rfl
      | _ => exact direct_case rfl
  | _ => exact direct_case rfl

end DualColoring.Uniform.Bounded.VM.Scalar.Controller
