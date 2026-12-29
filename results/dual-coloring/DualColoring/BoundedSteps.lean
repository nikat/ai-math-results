import DualColoring.BoundedRate
import DualColoring.MachineMask

/-!
# Transition counts for the bounded program language

These are the reference transitions on mathematical values. The separate
word and heap refinement must show which scalar operands and addresses fit.
The polynomial bound instruction computes a cap by repeated multiplication.
Its exponent is fixed in the program.
-/
namespace DualColoring.Uniform.Bounded
open Square Convolution
open Machine (decodeMask decoding Val Op put Enc)

inductive Source where
  | indices (len : Nat)
  | data (a : Val)
  | reduce (a : Val)
  | bits (t : Nat)

def Source.length : Source → Nat
  | .indices m => m
  | .data a | .reduce a => a.v.length
  | .bits t => 2^t

def Source.store (y v : Val) : Source → Val
  | .reduce _ => y
  | _ => .vec (y :: v.v)

inductive Frame where
  | first {b} (o : Op) (y z : Code b) (s : Val)
  | second {b} (o : Op) (x : Val) (z : Code b) (s : Val)
  | third (o : Op) (x y : Val)
  | applyTo {b} (f : Code b)
  | saveIn (f : Code true) (s : Val)
  | start {b} (byIndex : Bool) (d : Nat) (f : Code b) (s : Val)
  | seedOf {b} (d : Nat) (z f : Code b) (s : Val)
  | seeded {b} (d : Nat) (a : Val) (f : Code b) (s : Val)
  | dense (f : Code false) (s : Val)
  | decoded {b} (t i : Nat) (f : Code b) (s v : Val)
  | writeBit (t : Nat)
  | resume {b} (a : Source) (f : Code b) (s : Val) (i : Nat) (v : Val)

abbrev Stack := List Frame

inductive State where
  | enter {b} (c : Code b) (s : Val) (r : Stack)
  | ret (v : Val) (r : Stack)
  | power (d v : Nat) (r : Stack)
  | cap {b} (d bound : Nat) (a : Source) (f : Code b) (s v : Val) (r : Stack)
  | loop {b} (a : Source) (f : Code b) (s : Val) (i : Nat) (v : Val) (r : Stack)
  | decode (t i : Nat) (r : Stack)

open State

def next (n k : Nat) : State → State
  | .enter .arg s r => .ret s r
  | .enter (.lit i) _ r => .ret (.num i) r
  | .enter (.bound d) _ r => .power d 1 r
  | .enter (.calc o x y z) s r => .enter x s (.first o y z s :: r)
  | .enter (.up c) s r => .enter c s r
  | .enter (.use x f) s r => .enter x s (.applyTo f :: r)
  | .enter (.save x f) s r => .enter x s (.saveIn f s :: r)
  | .enter (.build d a f) s r => .enter a s (.start true d f s :: r)
  | .enter (.map d a f) s r => .enter a s (.start false d f s :: r)
  | .enter (.fold d a z f) s r => .enter a s (.seedOf d z f s :: r)
  | .enter (.dense t f) s r => .enter t s (.dense f s :: r)
  | .ret v [] => .ret v []
  | .ret x (.first o y z s :: r) => .enter y s (.second o x z s :: r)
  | .ret y (.second o x z s :: r) => .enter z s (.third o x y :: r)
  | .ret z (.third o x y :: r) => .ret (act x y z o) r
  | .ret v (.applyTo f :: r) => .enter f v r
  | .ret v (.saveIn f s :: r) => .enter f (.pair s v) r
  | .ret v (.start b d f s :: r) =>
    .cap d 1 (if b then .indices v.n else .data v) f s (.vec []) r
  | .ret a (.seedOf d z f s :: r) => .enter z s (.seeded d a f s :: r)
  | .ret v (.seeded d a f s :: r) => .cap d 1 (.reduce a) f s v r
  | .ret t (.dense f s :: r) =>
    let m := min t.n k
    .loop (.bits m) f s (2^m) (.vec []) r
  | .ret v (.writeBit t :: r) => .ret (.vec (.num t :: v.v)) r
  | .ret y (.decoded t i f s v :: r) =>
    .enter f (.pair s y) (.resume (.bits t) f s i v :: r)
  | .ret y (.resume a f s i v :: r) => .loop a f s i (a.store y v) r
  | .power 0 v r => .ret (.num v) r
  | .power (d+1) v r => .power d (v*(n+2)) r
  | .cap 0 u a f s v r => .loop a f s (min a.length u) v r
  | .cap (d+1) u a f s v r => .cap d (u*(n+2)) a f s v r
  | .loop _ _ _ 0 v r => .ret v r
  | .loop a f s (i+1) v r =>
    let tail := Frame.resume a f s i v :: r
    match a with
    | .indices _ => .enter f (.pair s (.num i)) tail
    | .data x => .enter f (.pair s (x.v[i]?.getD (.num 0))) tail
    | .reduce x => .enter f (.pair s (.pair (x.v[i]?.getD (.num 0)) v)) tail
    | .bits t => .decode t i (.decoded t i f s v :: r)
  | .decode 0 _ r => .ret (.vec []) r
  | .decode (t+1) i r =>
    if i < 2^t then .decode t i r else .decode t (i-2^t) (.writeBit t :: r)


/-- Exactly one transition per recursive call. Terminal states stutter. -/
def execute (n k : Nat) : Nat → State → State
  | 0, s => s
  | j+1, s => execute n k j (next n k s)

def Within (n k : Nat) (s t : State) (cap : Nat) : Prop :=
  ∃ j, j ≤ cap ∧ execute n k j s = t

variable {n k i j : Nat} {s t u : State} {b : Bool}

theorem execute_add (n k i j : Nat) (s : State) :
    execute n k (i+j) s = execute n k j (execute n k i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add,execute]
  | succ i ih => rw [Nat.succ_add,execute,execute,ih]

theorem Within.trans (h : Within n k s t i) (g : Within n k t u j) :
    Within n k s u (i+j) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨c,hc,f⟩ := g
  exact ⟨a+c,Nat.add_le_add ha hc,by rw [execute_add,e,f]⟩

theorem Within.mono (h : Within n k s t i) (he : i ≤ j) : Within n k s t j := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,Nat.le_trans ha he,e⟩

theorem step (n k : Nat) (s : State) : Within n k s (next n k s) 1 :=
  ⟨1,Nat.le_refl _,rfl⟩

theorem Within.before (h : Within n k t u i) (e : next n k s = t) :
    Within n k s u (1+i) := (step n k s).trans (e.symm ▸ h)

theorem Within.after (h : Within n k s t i) : Within n k s (next n k t) (i+1) :=
  h.trans (step _ _ _)

theorem Within.finish {v : Val} (h : Within n k s (.ret v []) i) (he : i ≤ j) :
    execute n k j s = .ret v [] := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans ha he)
  rw [execute_add,e]
  clear he
  induction c with
  | zero => rfl
  | succ c ih => exact ih

theorem decode_steps (n k t i : Nat) (r : Stack) :
    Within n k (.decode t i r) (.ret (put (decodeMask t i)) r) (1+2*t) := by
  induction t generalizing i r with
  | zero => exact step n k (.decode 0 i r)
  | succ t ih =>
    rw [decodeMask]
    split
    · exact ((ih i r).before (s := .decode (t+1) i r)
        (by rw [next,if_pos ‹_›])).mono (by omega)
    · have h := (ih (i-2^t) (.writeBit t :: r)).after
      exact (h.before (s := .decode (t+1) i r)
        (by rw [next,if_neg ‹_›])).mono (by omega)

theorem power_steps (n k d m : Nat) (r : Stack) :
    Within n k (.power d m r) (.ret (.num (m*(n+2)^d)) r) (d+1) := by
  induction d generalizing m with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact step n k (.power 0 m r)
  | succ d ih =>
    rw [Nat.pow_succ',← Nat.mul_assoc]
    exact ((ih (m*(n+2))).before (s := .power (d+1) m r) rfl).mono (by omega)

theorem cap_steps (n k d m : Nat) (a : Source) (f : Code b) (s v : Val) (r : Stack) :
    Within n k (.cap d m a f s v r)
      (.loop a f s (min a.length (m*(n+2)^d)) v r) (d+1) := by
  induction d generalizing m with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one]
    exact step n k (.cap 0 m a f s v r)
  | succ d ih =>
    rw [Nat.pow_succ',← Nat.mul_assoc]
    exact ((ih (m*(n+2))).before (s := .cap (d+1) m a f s v r) rfl).mono (by omega)

def Source.fetch (i : Nat) : Source → Val
  | .indices _ => .num i
  | .data x | .reduce x => x.v[i]?.getD (.num 0)
  | .bits t => put (decodeMask t i)

def Source.env (s y v : Val) : Source → Val
  | .reduce _ => .pair s (.pair y v)
  | _ => .pair s y

def Source.extra : Source → Nat
  | .bits t => 2*t
  | _ => 0

/-- Enter the loop body at the current address. Only a dense traversal
requires decoding. The destination pointer remains in the continuation. -/
theorem fetch_steps (n k : Nat) (a : Source) (f : Code b) (s : Val)
    (i : Nat) (v : Val) (r : Stack) :
    Within n k (.loop a f s (i+1) v r)
      (.enter f (a.env s (a.fetch i) v) (.resume a f s i v :: r)) (3+a.extra) := by
  cases a with
  | bits t =>
    have h := (decode_steps n k t i (.decoded t i f s v :: r)).after
    exact (h.before (s := .loop (.bits t) f s (i+1) v r) rfl).mono
      (by simp only [Source.extra]; omega)
  | _ => exact (step n k _).mono (by omega)

def Sim (n k : Nat) (c : Code b) : Prop :=
  ∀ s r, Within n k (.enter c s r) (.ret (c.run n k s) r) (c.rate n k)

def Source.action (a : Source) (n k : Nat) (f : Code b) (s y v : Val) :=
  a.store (f.run n k (a.env s y v)) v

theorem loop_steps {f : Code b} (hf : Sim n k f) (a : Source) (s v : Val)
    (r : Stack) (m : Nat) :
    Within n k (.loop a f s m v r)
      (.ret (((List.range m).map a.fetch).foldr (a.action n k f s) v) r)
      (1 + m * (5 + a.extra + f.rate n k)) := by
  induction m generalizing v with
  | zero => rw [Nat.zero_mul,Nat.add_zero]; exact step n k (.loop a f s 0 v r)
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.foldr_append,List.map_singleton,
      List.foldr_cons,List.foldr_nil]
    have h := ((fetch_steps n k a f s m v r).trans (hf _ _)).after
    have g := ih (a.action n k f s (a.fetch m) v)
    exact (h.trans g).mono (by rw [Nat.succ_mul]; omega)

theorem results (a : Source) (n k : Nat) (f : Code b) (s : Val) (l : List Val)
    (h : ∀ x v, a.env s x v = .pair s x)
    (g : ∀ y v, a.store y v = .vec (y :: v.v)) :
    l.foldr (a.action n k f s) (.vec []) =
      .vec (l.map (fun x => f.run n k (.pair s x))) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,Source.action,h,g,ih]; rfl

theorem take_fetch (x : Val) (m : Nat) :
    (List.range (min x.v.length m)).map (fun i => x.v[i]?.getD (.num 0)) =
      x.v.take m := by
  apply List.ext_getElem
  · simp [Nat.min_comm]
  intro i hi _
  have h : i < x.v.length := Nat.lt_of_lt_of_le
    (show i < min x.v.length m by simpa using hi) (Nat.min_le_left _ _)
  rw [List.getElem_map,List.getElem_range,List.getElem_take,List.getElem?_eq_getElem h]
  rfl

theorem capped {a : Source} {f : Code b} (hf : Sim n k f) (s v : Val)
    (r : Stack) (d : Nat) (ha : a.extra = 0) :
    Within n k (.cap d 1 a f s v r)
      (.ret (((List.range (min a.length ((n+2)^d))).map a.fetch).foldr
        (a.action n k f s) v) r) (d + 2 + (n+2)^d * (5 + f.rate n k)) := by
  have h := cap_steps n k d 1 a f s v r
  rw [Nat.one_mul] at h
  refine (h.trans (loop_steps hf a s v r _)).mono ?_
  simp only [ha,Nat.add_zero]
  have le := Nat.mul_le_mul_right (5+f.rate n k) (Nat.min_le_right a.length ((n+2)^d))
  omega

theorem simulate (n k : Nat) (c : Code b) : Sim n k c := by
  induction c with
  | arg => exact fun s r => step n k (.enter .arg s r)
  | lit i => exact fun s r => step n k (.enter (.lit i) s r)
  | bound d =>
    intro s r
    rw [Code.rate,Code.run]
    have h := power_steps n k d 1 r
    rw [Nat.one_mul] at h
    exact (h.before (s := .enter (.bound d) s r) rfl).mono (by omega)
  | «calc» o x y z hx hy hz =>
    intro s r
    rw [Code.rate,Code.run]
    have a := (hx s (.first o y z s :: r)).after
    have b' := (hy s (.second o (x.run n k s) z s :: r)).after
    have c := (hz s (.third o (x.run n k s) (y.run n k s) :: r)).after
    exact (((step n k (.enter (.calc o x y z) s r)).trans a).trans b' |>.trans c).mono (by omega)
  | up x hx =>
    intro s r
    exact (step n k (.enter (.up x) s r)).trans (hx s r)
  | use x f hx hf =>
    intro s r
    rw [Code.rate,Code.run]
    have a := (hx s (.applyTo f :: r)).after
    exact (((step n k (.enter (.use x f) s r)).trans a).trans (hf (x.run n k s) r)).mono (by omega)
  | save x f hx hf =>
    intro s r
    rw [Code.rate,Code.run]
    have a := (hx s (.saveIn f s :: r)).after
    exact (((step n k (.enter (.save x f) s r)).trans a).trans
      (hf (.pair s (x.run n k s)) r)).mono (by omega)
  | build d x f hx hf =>
    intro s r
    rw [Code.rate,Code.run]
    let a := Source.indices (x.run n k s).n
    have g := capped (a := a) hf s (.vec []) r d rfl
    rw [results _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl), List.map_map] at g
    have p := (hx s (.start true d f s :: r)).after
    exact (((step n k (.enter (.build d x f) s r)).trans p).trans g).mono (by omega)
  | map d x f hx hf =>
    intro s r
    rw [Code.rate,Code.run]
    let a := Source.data (x.run n k s)
    have g := capped (a := a) hf s (.vec []) r d rfl
    rw [results _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)] at g
    have e : (List.range (min a.length ((n+2)^d))).map a.fetch =
        (x.run n k s).v.take ((n+2)^d) := take_fetch _ _
    rw [e] at g
    have p := (hx s (.start false d f s :: r)).after
    exact (((step n k (.enter (.map d x f) s r)).trans p).trans g).mono (by omega)
  | fold d x z f hx hz hf =>
    intro s r
    rw [Code.rate,Code.run]
    let a := Source.reduce (x.run n k s)
    have g := capped (a := a) hf s (z.run n k s) r d rfl
    have e : (List.range (min a.length ((n+2)^d))).map a.fetch =
        (x.run n k s).v.take ((n+2)^d) := take_fetch _ _
    rw [e] at g
    have p := (hx s (.seedOf d z f s :: r)).after
    have q := (hz s (.seeded d (x.run n k s) f s :: r)).after
    exact ((((step n k (.enter (.fold d x z f) s r)).trans p).trans q).trans g).mono (by omega)
  | dense t f ht hf =>
    intro s r
    rw [Code.rate,Code.run]
    let m := min (t.run n k s).n k
    have g := loop_steps hf (.bits m) s (.vec []) r (2^m)
    rw [results _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)] at g
    have e : (List.range (2^m)).map (Source.bits m).fetch =
        (masks (layout m)).map put := by
      rw [← decoding,List.map_map]; rfl
    rw [e,List.map_map] at g
    have p := (ht s (.dense f s :: r)).after
    refine (((step n k (.enter (.dense t f) s r)).trans p).trans g).mono ?_
    simp only [Source.extra]
    have le : m ≤ k := Nat.min_le_right _ _
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) le)
      (show 5+2*m+f.rate n k ≤ 5+2*k+f.rate n k by omega)
    omega

end DualColoring.Uniform.Bounded
