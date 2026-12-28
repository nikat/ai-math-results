import DualColoring.UniformAddress

/-!
# A first-order word and array language

The grade false permits arithmetic, immutable arrays and nested polynomial
loops. Grade true also permits a dense pass. The inner body of a dense
pass has grade false. A saved value is accessed through a handle.
The numerical exponents in loop caps are part of the finite program.
-/
namespace DualColoring.Uniform.Machine
open scoped List
open Binary RAM RAM.Word Square Convolution

inductive Val where
  | num : Nat → Val
  | pair : Val → Val → Val
  | vec : List Val → Val

def Val.n : Val → Nat | .num x => x | _ => 0
def Val.l : Val → Val | .pair x _ => x | _ => .num 0
def Val.r : Val → Val | .pair _ x => x | _ => .num 0
def Val.v : Val → List Val | .vec a => a | _ => []

class Enc (α : Type) where
  put : α → Val
export Enc (put)
instance : Enc Nat := ⟨Val.num⟩
instance : Enc Bool := ⟨fun b => .num b.toNat⟩
instance {α β : Type} [Enc α] [Enc β] : Enc (α × β) := ⟨fun x => .pair (put x.1) (put x.2)⟩
instance {α : Type} [Enc α] : Enc (List α) := ⟨fun l => .vec (l.map put)⟩
instance {α : Type} [Enc α] : Enc (Array α) := ⟨fun a => put a.toList⟩
instance : Enc (Move Nat) := ⟨fun m => put ((m.i,m.j),(m.c,m.d))⟩
instance : Enc CodeField := ⟨fun W => put (((W.tab.q,W.zero),(W.one,W.d)),(W.tab.add,W.tab.mul))⟩

inductive Op where
  | plus | minus | times | quot | rem | lt | le | eq | band | bor | bnot
  | log | pow2 | pair | fst | snd | length | get | cond | empty

def Op.act (a b c : Val) : Op → Val
  | .plus => put (a.n+b.n)
  | .minus => put (a.n-b.n)
  | .times => put (a.n*b.n)
  | .quot => put (a.n/b.n)
  | .rem => put (a.n%b.n)
  | .lt => put (decide (a.n < b.n))
  | .le => put (decide (a.n ≤ b.n))
  | .eq => put (a.n == b.n)
  | .band => put ((a.n != 0) && (b.n != 0))
  | .bor => put ((a.n != 0) || (b.n != 0))
  | .bnot => put (a.n == 0)
  | .log => put a.n.log2
  | .pow2 => put (2^a.n : Nat)
  | .pair => .pair a b
  | .fst => a.l
  | .snd => a.r
  | .length => put a.v.length
  | .get => a.v[b.n]?.getD c
  | .cond => if a.n == 0 then c else b
  | .empty => .vec []

inductive Code : Bool → Type where
  | arg {b} : Code b
  | lit {b} (i : Nat) : Code b
  | calc {b} (op : Op) (a b' c : Code b) : Code b
  | up (a : Code false) : Code true
  | use {b} (a : Code false) (f : Code b) : Code b
  | save (a f : Code true) : Code true
  | build {b} (d : Nat) (count : Code false) (body : Code b) : Code b
  | map {b} (d : Nat) (a : Code false) (body : Code b) : Code b
  | fold {b} (d : Nat) (a : Code false) (z body : Code b) : Code b
  | dense (t body : Code false) : Code true

def Code.run (n k : Nat) (s : Val) : {b : Bool} → Code b → Val
  | _, .arg => s
  | _, .lit i => .num i
  | _, .calc op x y z => op.act (x.run n k s) (y.run n k s) (z.run n k s)
  | _, .up x => x.run n k s
  | _, .use x f => f.run n k (x.run n k s)
  | _, .save x f => f.run n k (.pair s (x.run n k s))
  | _, .build d count f =>
    let m := min (count.run n k s).n ((n+2)^d)
    .vec ((List.range m).map (fun i => f.run n k (.pair s (.num i))))
  | _, .map d a f =>
    .vec (((a.run n k s).v.take ((n+2)^d)).map (fun v => f.run n k (.pair s v)))
  | _, .fold d a z f =>
    let l := (a.run n k s).v.take ((n+2)^d)
    l.foldr (fun i v => f.run n k (.pair s (.pair i v))) (z.run n k s)
  | _, .dense t f =>
    let m := min (t.run n k s).n k
    .vec ((masks (layout m)).map (fun u => f.run n k (.pair s (put u))))

structure Ctx where
  X : Type
  n : X → Nat
  k : X → Nat
  hk : ∀ x, k x ≤ n x
  reg : X → Val

structure Ext (Δ Γ : Ctx) where
  get : Δ.X → Γ.X
  n : ∀ y, Δ.n y = Γ.n (get y)
  k : ∀ y, Δ.k y = Γ.k (get y)
  proj : Code false
  ok : ∀ y, proj.run (Δ.n y) (Δ.k y) (Δ.reg y) = Γ.reg (get y)

variable {Γ Δ Θ : Ctx} {α β : Type} [Enc α] [Enc β] {b : Bool}

def Ext.refl (Γ : Ctx) : Ext Γ Γ :=
  ⟨id,fun _ => rfl,fun _ => rfl,.arg,fun _ => rfl⟩

def Ext.comp (p : Ext Δ Γ) (q : Ext Θ Δ) : Ext Θ Γ where
  get y := p.get (q.get y)
  n y := (q.n y).trans (p.n _)
  k y := (q.k y).trans (p.k _)
  proj := .use q.proj p.proj
  ok y := by rw [Code.run,q.ok,q.n,q.k,p.ok]

def Ctx.more (Γ : Ctx) (Y : Type) (g : Y → Γ.X) (r : Y → Val) : Ctx :=
  ⟨Y,fun y => Γ.n (g y),fun y => Γ.k (g y),fun y => Γ.hk (g y),
    fun y => .pair (Γ.reg (g y)) (r y)⟩
def Ctx.back (Γ : Ctx) (Y : Type) (g : Y → Γ.X) (r : Y → Val) : Ext (Γ.more Y g r) Γ :=
  ⟨g,fun _ => rfl,fun _ => rfl,.calc .fst .arg .arg .arg,fun _ => rfl⟩

def Small (Γ : Ctx) (f : Γ.X → Nat) := ∃ d : Nat, ∀ x, f x ≤ (Γ.n x + 2)^d
def Real (Γ : Ctx) (b : Bool) {α : Type} [Enc α] (f : Γ.X → α) :=
  ∃ c : Code b, ∀ x, c.run (Γ.n x) (Γ.k x) (Γ.reg x) = put (f x)
abbrev P (Γ : Ctx) {α : Type} [Enc α] (f : Γ.X → α) := Real Γ false f
abbrev D (Γ : Ctx) {α : Type} [Enc α] (f : Γ.X → α) := Real Γ true f

theorem Small.n (Γ : Ctx) : Small Γ Γ.n := ⟨1,fun x => by simp⟩
theorem Small.const (Γ : Ctx) (m : Nat) : Small Γ (fun _ => m) :=
  ⟨m,fun x => Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
    (Nat.pow_le_pow_left (by omega) _)⟩
theorem Small.mono {f g : Γ.X → Nat} (h : Small Γ f) (hle : ∀ x, g x ≤ f x) : Small Γ g :=
  let ⟨d,e⟩ := h
  ⟨d,fun x => Nat.le_trans (hle x) (e x)⟩
theorem Small.lift {f : Γ.X → Nat} (h : Small Γ f) (p : Ext Δ Γ) :
    Small Δ (fun y => f (p.get y)) := by
  obtain ⟨d,e⟩ := h
  exact ⟨d,fun y => by rw [p.n]; exact e _⟩
theorem Small.mul {f g : Γ.X → Nat} (h : Small Γ f) (j : Small Γ g) :
    Small Γ (fun x => f x * g x) := by
  obtain ⟨d,e⟩ := h
  obtain ⟨i,r⟩ := j
  exact ⟨d+i,fun x => by rw [Nat.pow_add]; exact Nat.mul_le_mul (e _) (r _)⟩
theorem Small.add {f g : Γ.X → Nat} (h : Small Γ f) (j : Small Γ g) :
    Small Γ (fun x => f x + g x) := by
  obtain ⟨d,e⟩ := h
  obtain ⟨i,r⟩ := j
  refine ⟨d+i+1,fun x => ?_⟩
  have a := Nat.le_trans (e x) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d i))
  have c := Nat.le_trans (r x) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left i d))
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add a c) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))
theorem Small.succ {f : Γ.X → Nat} (h : Small Γ f) : Small Γ (fun x => f x + 1) :=
  h.add (Small.const Γ 1)

namespace Real
variable {f g : Γ.X → α}

theorem eq (h : Real Γ b f) (he : ∀ x, f x = g x) : Real Γ b g := funext he ▸ h
theorem lift (h : Real Γ b f) (p : Ext Δ Γ) : Real Δ b (fun y => f (p.get y)) := by
  obtain ⟨c,e⟩ := h
  exact ⟨.use p.proj c,fun y => by rw [Code.run,p.ok,p.n,p.k,e]⟩
theorem big (h : P Γ f) : D Γ f := by
  obtain ⟨c,e⟩ := h
  exact ⟨.up c,fun x => by rw [Code.run,e]⟩

theorem share (h : D Γ f) {v : Γ.X → β}
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ), P Δ (fun y => f (p.get y)) →
      D Δ (fun y => v (p.get y))) : D Γ v := by
  obtain ⟨a,e⟩ := h
  obtain ⟨c,r⟩ := body _ (Γ.back Γ.X id (fun x => put (f x)))
    ⟨.calc .snd .arg .arg .arg,fun _ => rfl⟩
  exact ⟨.save a c,fun x => by rw [Code.run,e]; exact r x⟩

theorem num (Γ : Ctx) (m : Nat) : P Γ (fun _ => m) := ⟨.lit m,fun _ => rfl⟩
theorem bool (Γ : Ctx) (m : Bool) : P Γ (fun _ => m) := ⟨.lit m.toNat,fun _ => rfl⟩
theorem nil (Γ : Ctx) : P Γ (fun _ => ([] : List α)) := ⟨.calc .empty .arg .arg .arg,fun _ => rfl⟩
theorem empty (Γ : Ctx) : P Γ (fun _ => (#[] : Array α)) := ⟨.calc .empty .arg .arg .arg,fun _ => rfl⟩

theorem op {γ δ : Type} [Enc γ] [Enc δ] {x : Γ.X → α} {y : Γ.X → β} {z : Γ.X → γ}
    (o : Op) (hx : Real Γ b x) (hy : Real Γ b y) (hz : Real Γ b z)
    {w : Γ.X → δ} (hw : ∀ i, o.act (put (x i)) (put (y i)) (put (z i)) = put (w i)) :
    Real Γ b w := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨c,r⟩ := hy
  obtain ⟨d,s⟩ := hz
  exact ⟨.calc o a c d,fun i => by rw [Code.run,h,r,s,hw]⟩

variable {x y : Γ.X → Nat} {i j : Γ.X → Bool}
theorem add (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => x a + y a) :=
  op .plus h j h (fun _ => rfl)
theorem sub (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => x a - y a) :=
  op .minus h j h (fun _ => rfl)
theorem mul (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => x a * y a) :=
  op .times h j h (fun _ => rfl)
theorem div (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => x a / y a) :=
  op .quot h j h (fun _ => rfl)
theorem mod (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => x a % y a) :=
  op .rem h j h (fun _ => rfl)
theorem lt (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => decide (x a < y a)) :=
  op .lt h j h (fun _ => rfl)
theorem le (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => decide (x a ≤ y a)) :=
  op .le h j h (fun _ => rfl)
theorem beq (h : Real Γ b x) (j : Real Γ b y) : Real Γ b (fun a => x a == y a) :=
  op .eq h j h (fun _ => rfl)
theorem log (h : Real Γ b x) : Real Γ b (fun a => (x a).log2) :=
  op .log h h h (fun _ => rfl)
theorem pow2 (h : Real Γ b x) : Real Γ b (fun a => (2^(x a) : Nat)) :=
  op .pow2 h h h (fun _ => rfl)
theorem and (h : Real Γ b i) (r : Real Γ b j) : Real Γ b (fun a => i a && j a) :=
  op .band h r h (fun a => by cases i a <;> cases j a <;> rfl)
theorem or (h : Real Γ b i) (r : Real Γ b j) : Real Γ b (fun a => i a || j a) :=
  op .bor h r h (fun a => by cases i a <;> cases j a <;> rfl)
theorem not (h : Real Γ b i) : Real Γ b (fun a => !(i a)) :=
  op .bnot h h h (fun a => by cases i a <;> rfl)
theorem cond (h : Real Γ b i) (r : Real Γ b f) (s : Real Γ b g) :
    Real Γ b (fun a => if i a then f a else g a) :=
  op .cond h r s (fun a => by cases i a <;> rfl)
theorem pair {v : Γ.X → β} (h : Real Γ b f) (r : Real Γ b v) :
    Real Γ b (fun a => (f a,v a)) := op .pair h r h (fun _ => rfl)
theorem fst {v : Γ.X → α × β} (h : Real Γ b v) : Real Γ b (fun a => (v a).1) :=
  op .fst h h h (fun _ => rfl)
theorem snd {v : Γ.X → α × β} (h : Real Γ b v) : Real Γ b (fun a => (v a).2) :=
  op .snd h h h (fun _ => rfl)
variable {l : Γ.X → List α} {a : Γ.X → Array α}
theorem length (h : Real Γ b l) : Real Γ b (fun x => (l x).length) :=
  op .length h h h (fun x => by
    change put ((l x).map put).length = _
    rw [List.length_map])
theorem toArray (h : Real Γ b l) : Real Γ b (fun x => (l x).toArray) := by
  obtain ⟨c,e⟩ := h
  exact ⟨c,fun x => by rw [e]; change put (l x) = put (l x).toArray.toList; simp⟩
theorem toList (h : Real Γ b a) : Real Γ b (fun x => (a x).toList) := h
theorem size (h : Real Γ b a) : Real Γ b (fun x => (a x).size) :=
  h.toList.length.eq (fun _ => Array.length_toList)
theorem atD (h : Real Γ b l) (r : Real Γ b x) (s : Real Γ b f) :
    Real Γ b (fun y => (l y)[x y]?.getD (f y)) :=
  op .get h r s (fun i => by
    change ((l i).map put)[x i]?.getD (put (f i)) = _
    rw [List.getElem?_map]
    cases (l i)[x i]? <;> rfl)
theorem get (h : Real Γ b a) (r : Real Γ b x) (s : Real Γ b f) :
    Real Γ b (fun y => (a y)[x y]?.getD (f y)) :=
  (h.toList.atD r s).eq (fun i => by simp)

theorem range (h : P Γ x) (s : Small Γ x) : P Γ (fun i => List.range (x i)) := by
  obtain ⟨a,e⟩ := h
  obtain ⟨d,r⟩ := s
  refine ⟨.build d a (.calc .snd .arg .arg .arg), fun i => ?_⟩
  rw [Code.run,e]
  change Val.vec ((List.range (min (x i) _)).map _) = _
  rw [Nat.min_eq_left (r i)]
  rfl

theorem map (h : P Γ l) (s : Small Γ (fun x => (l x).length)) (u : Γ.X → α → β)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α), P Δ a →
      (∀ y, a y ∈ l (p.get y)) → Real Δ b (fun y => u (p.get y) (a y))) :
    Real Γ b (fun x => (l x).map (u x)) := by
  let Y := (i : Γ.X) × {j // j ∈ l i}
  let g := fun y : Y => y.1
  let v := fun y : Y => y.2.val
  let p := Γ.back Y g (fun y => put (v y))
  obtain ⟨c,w⟩ := body _ p v ⟨.calc .snd .arg .arg .arg,fun _ => rfl⟩ (fun y => y.2.property)
  obtain ⟨a,e⟩ := h
  obtain ⟨d,r⟩ := s
  refine ⟨.map d a c,fun i => ?_⟩
  rw [Code.run,e]
  change Val.vec ((((l i).map put).take ((Γ.n i+2)^d)).map _) = Val.vec (((l i).map (u i)).map put)
  rw [List.take_of_length_le (by simpa using r i),List.map_map,List.map_map]
  exact congrArg Val.vec (List.map_congr_left (fun j hj => w ⟨i,j,hj⟩))

theorem tab {t : Γ.X → Nat} (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (u : Γ.X → Mask → Work Nat)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (s : Δ.X → Mask), P Δ s →
      (∀ y, s y ∈ masks (layout (t (p.get y)))) → P Δ (fun y => (u (p.get y) (s y)).val)) :
    D Γ (fun x => (Uniform.tab (t x) (u x)).val) := by
  let Y := (i : Γ.X) × {j // j ∈ masks (layout (t i))}
  let g := fun y : Y => y.1
  let v := fun y : Y => y.2.val
  let p := Γ.back Y g (fun y => put (v y))
  obtain ⟨c,w⟩ := body _ p v ⟨.calc .snd .arg .arg .arg,fun _ => rfl⟩ (fun y => y.2.property)
  obtain ⟨a,e⟩ := ht
  refine ⟨.dense a c,fun i => ?_⟩
  rw [Code.run,e]
  change Val.vec ((masks (layout (min (t i) (Γ.k i)))).map _) =
    Val.vec ((Uniform.tab (t i) (u i)).val.toList.map put)
  rw [Nat.min_eq_left (hk i)]
  simp only [Uniform.tab,bind_val,tick_val,walk_val,enumerate_val,List.toList_toArray,List.map_map]
  exact congrArg Val.vec (List.map_congr_left (fun j hj => w ⟨i,j,hj⟩))

theorem foldrFull (h : P Γ l) (s : Small Γ (fun x => (l x).length))
    {z : Γ.X → β} (hz : Real Γ b z) (u : Γ.X → α → β → β)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α) (v : Δ.X → β),
      P Δ a → P Δ v → (∀ y, a y ∈ l (p.get y)) →
      (∀ y, ∃ us : List α, us <+ l (p.get y) ∧ v y = us.foldr (u (p.get y)) (z (p.get y))) →
      Real Δ b (fun y => u (p.get y) (a y) (v y))) :
    Real Γ b (fun x => (l x).foldr (u x) (z x)) := by
  let Y := (i : Γ.X) × {j : α × List α // j.1 ∈ l i ∧ j.2 <+ l i}
  let g := fun y : Y => y.1
  let j := fun y : Y => y.2.val.1
  let v := fun y : Y => y.2.val.2.foldr (u y.1) (z y.1)
  let p := Γ.back Y g (fun y => put (j y,v y))
  let last : Code false := .calc .snd .arg .arg .arg
  obtain ⟨c,w⟩ := body _ p j v ⟨.calc .fst last last last,fun _ => rfl⟩
    ⟨.calc .snd last last last,fun _ => rfl⟩ (fun y => y.2.property.1)
    (fun y => ⟨_,y.2.property.2,rfl⟩)
  obtain ⟨a,e⟩ := h
  obtain ⟨d,r⟩ := s
  obtain ⟨init,he⟩ := hz
  refine ⟨.fold d a init c,fun i => ?_⟩
  rw [Code.run,e,he]
  change (((l i).map put).take ((Γ.n i + 2)^d)).foldr _ _ = _
  rw [List.take_of_length_le (by simpa using r i)]
  have aux (us : List α) (hu : us <+ l i) :
      (us.map put).foldr (fun a v => c.run (Γ.n i) (Γ.k i)
        (.pair (Γ.reg i) (.pair a v))) (put (z i)) = put (us.foldr (u i) (z i)) := by
    induction us with
    | nil => rfl
    | cons a us ih =>
      rw [List.map_cons,List.foldr_cons,ih (List.Sublist.cons a (List.Sublist.refl us) |>.trans hu)]
      exact w ⟨i,(a,us),hu.subset List.mem_cons_self,
        (List.Sublist.cons a (List.Sublist.refl us)).trans hu⟩
  exact aux _ (List.Sublist.refl _)

theorem foldrSuffix (h : P Γ l) (s : Small Γ (fun x => (l x).length))
    {z : Γ.X → β} (hz : Real Γ b z) (u : Γ.X → α → β → β)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α) (v : Δ.X → β),
      P Δ a → P Δ v → (∀ y, a y ∈ l (p.get y)) →
      (∀ y, ∃ us : List α, us.length ≤ (l (p.get y)).length ∧ v y = us.foldr (u (p.get y)) (z (p.get y))) →
      Real Δ b (fun y => u (p.get y) (a y) (v y))) :
    Real Γ b (fun x => (l x).foldr (u x) (z x)) := by
  refine foldrFull h s hz u (fun Δ p a v ha hv hm hu => body Δ p a v ha hv hm ?_)
  intro y
  obtain ⟨us,r,e⟩ := hu y
  exact ⟨us,r.length_le,e⟩

theorem foldr (h : P Γ l) (s : Small Γ (fun x => (l x).length))
    {z : Γ.X → β} (hz : Real Γ b z) (u : Γ.X → α → β → β)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α) (v : Δ.X → β),
      P Δ a → P Δ v → (∀ y, a y ∈ l (p.get y)) →
      Real Δ b (fun y => u (p.get y) (a y) (v y))) :
    Real Γ b (fun x => (l x).foldr (u x) (z x)) :=
  foldrFull h s hz u (fun Δ p a v ha hv hm _ => body Δ p a v ha hv hm)

theorem foldrInv (h : P Γ l) (s : Small Γ (fun x => (l x).length))
    {z : Γ.X → β} (hz : Real Γ b z) (I : Γ.X → β → Prop) (hi : ∀ x, I x (z x))
    (u : Γ.X → α → β → β)
    (closed : ∀ x a v, a ∈ l x → I x v → I x (u x a v))
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α) (v : Δ.X → β),
      P Δ a → P Δ v → (∀ y, a y ∈ l (p.get y)) →
      (∀ y, I (p.get y) (v y)) →
      Real Δ b (fun y => u (p.get y) (a y) (v y))) :
    Real Γ b (fun x => (l x).foldr (u x) (z x)) := by
  refine foldrFull h s hz u (fun Δ p a v ha hv hm hu => body Δ p a v ha hv hm ?_)
  intro y
  obtain ⟨us,r,e⟩ := hu y
  rw [e]
  clear e
  induction us with
  | nil => exact hi _
  | cons j us ih =>
    exact closed _ j _ (r.subset List.mem_cons_self)
      (ih ((List.Sublist.cons j (List.Sublist.refl us)).trans r))

variable {W : Γ.X → CodeField} {m : Γ.X → Move Nat}
theorem unpackField (h : P Γ W) :
    P Γ (fun i => ((((W i).tab.q,(W i).zero),((W i).one,(W i).d)),((W i).tab.add,(W i).tab.mul))) := h
theorem zero (h : P Γ W) : P Γ (fun i => (W i).zero) := h.unpackField.fst.fst.snd
theorem one (h : P Γ W) : P Γ (fun i => (W i).one) := h.unpackField.fst.snd.fst
theorem order (h : P Γ W) : P Γ (fun i => (W i).tab.q) := h.unpackField.fst.fst.fst
theorem alu (h : P Γ W) (hb : P Γ i) (hx : P Γ x) (hy : P Γ y) :
    P Γ (fun a => Uniform.alu (direct (W a)).tab (i a) (x a) (y a)) := by
  have c := h.unpackField.snd
  exact (hb.cond c.snd c.fst).get (hy.add (h.order.mul hx)) (num Γ 0)
theorem move {u v : Γ.X → Nat} (hx : P Γ x) (hy : P Γ y) (hu : P Γ u) (hv : P Γ v) :
    P Γ (fun a => (⟨x a,y a,u a,v a⟩ : Move Nat)) :=
  (hx.pair hy).pair (hu.pair hv)
theorem mi (h : P Γ m) : P Γ (fun a => (m a).i) :=
  (show P Γ (fun a => (((m a).i,(m a).j),((m a).c,(m a).d))) from h).fst.fst
theorem mj (h : P Γ m) : P Γ (fun a => (m a).j) :=
  (show P Γ (fun a => (((m a).i,(m a).j),((m a).c,(m a).d))) from h).fst.snd
theorem mc (h : P Γ m) : P Γ (fun a => (m a).c) :=
  (show P Γ (fun a => (((m a).i,(m a).j),((m a).c,(m a).d))) from h).snd.fst
theorem md (h : P Γ m) : P Γ (fun a => (m a).d) :=
  (show P Γ (fun a => (((m a).i,(m a).j),((m a).c,(m a).d))) from h).snd.snd

theorem build (h : P Γ x) (s : Small Γ x) (u : Γ.X → List α) (sz : ∀ y, (u y).length = x y)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (i : Δ.X → Nat), P Δ i →
      ∀ hi : ∀ y, i y < (u (p.get y)).length,
        P Δ (fun y => (u (p.get y))[i y]'(hi y))) : P Γ u := by
  let Y := (i : Γ.X) × Fin (u i).length
  let p := Γ.back Y (fun y => y.1) (fun y => put y.2.val)
  obtain ⟨c,w⟩ := body _ p (fun y => y.2.val) ⟨.calc .snd .arg .arg .arg,fun _ => rfl⟩
    (fun y => y.2.isLt)
  obtain ⟨a,e⟩ := h
  obtain ⟨d,r⟩ := s
  refine ⟨.build d a c,fun i => ?_⟩
  rw [Code.run,e]
  change Val.vec ((List.range (min (x i) _)).map _) = Val.vec ((u i).map put)
  rw [Nat.min_eq_left (r i),← sz]
  apply congrArg Val.vec
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  simp only [List.getElem_map,List.getElem_range]
  exact w ⟨i,⟨j,by simpa using h₂⟩⟩

theorem atIndex (h : P Γ l) (r : P Γ x) (hi : ∀ y, x y < (l y).length) :
    P Γ (fun y => (l y)[x y]'(hi y)) := by
  obtain ⟨c,e⟩ := h
  obtain ⟨d,t⟩ := r
  refine ⟨.calc .get c d .arg,fun i => ?_⟩
  rw [Code.run,e,t]
  change ((l i).map put)[x i]?.getD _ = _
  rw [List.getElem?_map,List.getElem?_eq_getElem (hi i)]
  rfl

theorem cons (h : P Γ f) (j : P Γ l) (s : Small Γ (fun x => (l x).length)) :
    P Γ (fun x => f x :: l x) := by
  refine build (j.length.add (num Γ 1)) s.succ _ (fun _ => rfl) ?_
  intro Δ p i hi hv
  refine ((hi.beq (num Δ 0)).cond (h.lift p) ((j.lift p).atD (hi.sub (num Δ 1)) (h.lift p))).eq ?_
  intro y
  have hy := hv y
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hy]
  cases ht : i y with
  | zero => simp
  | succ m =>
    have hm : m < (l (p.get y)).length := by simpa [ht] using hy
    simp [List.getElem?_eq_getElem hm]

theorem reverse (h : P Γ l) (s : Small Γ (fun x => (l x).length)) :
    P Γ (fun x => (l x).reverse) := by
  refine build h.length s _ (fun _ => List.length_reverse) ?_
  intro Δ p i hi hv
  refine ((h.lift p).atIndex (((h.lift p).length.sub (num Δ 1)).sub hi) ?_).eq ?_
  · intro y; have a := hv y; rw [List.length_reverse] at a; omega
  · intro y; rw [List.getElem_reverse]

theorem take (r : P Γ x) (h : P Γ l) (s : Small Γ (fun x => (l x).length)) :
    P Γ (fun i => (l i).take (x i)) := by
  have m : P Γ (fun i => min (x i) (l i).length) :=
    ((r.le h.length).cond r h.length).eq (fun i => by simp [Nat.min_def])
  refine build m (s.mono (fun i => Nat.min_le_right _ _)) _ (fun _ => List.length_take) ?_
  intro Δ p i hi hv
  refine ((h.lift p).atIndex hi ?_).eq ?_
  · intro y; have a := hv y; rw [List.length_take] at a; exact Nat.lt_of_lt_of_le a (Nat.min_le_right _ _)
  · intro y; rw [List.getElem_take]

theorem append {r : Γ.X → List α} (h : P Γ l) (j : P Γ r)
    (s : Small Γ (fun x => (l x).length)) (u : Small Γ (fun x => (r x).length)) :
    P Γ (fun x => l x ++ r x) := by
  have e (i : Γ.X) (xs : List α) : xs.foldr List.cons (r i) = xs ++ r i := by
    induction xs <;> simp [*]
  refine (foldrSuffix h s j (fun _ => List.cons) ?_).eq (fun i => e i _)
  intro Δ p a v ha hv _ hu
  refine ha.cons hv (((s.add u).lift p).mono ?_)
  intro y
  obtain ⟨us,w,rfl'⟩ := hu y
  rw [rfl',e,List.length_append]
  exact Nat.add_le_add_right w _

theorem push (h : P Γ a) (j : P Γ f) (s : Small Γ (fun x => (a x).size)) :
    P Γ (fun x => (a x).push (f x)) := by
  have r := j.cons (nil Γ) (Small.const Γ 0)
  exact (h.toList.append r (s.mono (fun _ => by simp)) (Small.const Γ 1)).toArray.eq (fun _ => by apply Array.toList_inj.mp; simp)

theorem layout (h : P Γ x) (s : Small Γ x) : P Γ (fun i => Square.layout (x i)) :=
  (range h s).reverse (s.mono (fun _ => by simp))

variable {t j' : Γ.X → Nat} {u : Γ.X → List Nat}

theorem mem (h : P Γ t) (j : P Γ u) (s : Small Γ (fun x => (u x).length)) :
    P Γ (fun i => decide (t i ∈ u i)) := by
  refine (foldr j s (bool Γ false) (fun i a v => (t i == a) || v)
    (fun _ p _ _ ha hv _ => ((h.lift p).beq ha).or hv)).eq ?_
  intro i
  induction u i with
  | nil => simp
  | cons a us ih => by_cases ha : t i = a <;> simp [ih,ha]

theorem read {A : Γ.X → Vec} (h : P Γ A) (j : P Γ u) (s : Small Γ (fun x => (u x).length)) :
    P Γ (fun i => Uniform.read (A i) (u i)) := by
  have off := foldr j s (num Γ 0) (fun _ a v => 2^a+v) (fun _ _ _ _ ha hv _ => ha.pow2.add hv)
  refine h.get (off.eq ?_) (num Γ 0)
  intro i
  induction u i <;> simp [index, *]

theorem erase (h : P Γ u) (j : P Γ t) (s : Small Γ (fun x => (u x).length)) :
    P Γ (fun i => (u i).erase (t i)) := by
  let step := fun (x : Γ.X) (a : Nat) (v : List Nat × List Nat) =>
    (a :: v.1, if a == t x then v.1 else a :: v.2)
  have e (x : Γ.X) (l : List Nat) : l.foldr (step x) ([],[]) = (l,l.erase (t x)) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons,ih,List.erase_cons]
  have z := nil (α := Nat) Γ
  refine (foldrSuffix h s (z.pair z) step ?_).snd.eq (fun x => congrArg Prod.snd (e x _))
  intro Δ p a v ha hv _ hu
  have s₁ : Small Δ (fun y => (v y).1.length) := by
    refine (s.lift p).mono ?_
    intro y
    obtain ⟨l,r,m⟩ := hu y
    rw [m,e]
    exact r
  have s₂ : Small Δ (fun y => (v y).2.length) := by
    refine (s.lift p).mono ?_
    intro y
    obtain ⟨l,r,m⟩ := hu y
    rw [m,e]
    exact Nat.le_trans List.erase_sublist.length_le r
  exact (ha.cons hv.fst s₁).pair ((ha.beq (j.lift p)).cond hv.fst (ha.cons hv.snd s₂))

theorem selectList (h : P Γ l) (s : Small Γ (fun x => (l x).length)) (u : Γ.X → α → Bool)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (a : Δ.X → α), P Δ a →
      (∀ y, a y ∈ l (p.get y)) → P Δ (fun y => u (p.get y) (a y))) :
    P Γ (fun x => (l x).filter (u x)) := by
  let step := fun i a (v : List α) => if u i a then a :: v else v
  have e (x : Γ.X) (xs : List α) : xs.foldr (step x) [] = xs.filter (u x) := by
    induction xs <;> simp [List.filter_cons,step, *]
  refine (foldrSuffix h s (nil Γ) step ?_).eq (fun x => e x _)
  intro Δ p a v ha hv hm hu
  refine (body Δ p a ha hm).cond (ha.cons hv ((s.lift p).mono ?_)) hv
  intro y
  obtain ⟨us,w,r⟩ := hu y
  rw [r,e]
  exact Nat.le_trans (List.length_filter_le _ _) w

theorem setBit (ht : P Γ t) (hj : P Γ j') (hu : P Γ u) (st : Small Γ t)
    (su : Small Γ (fun i => (u i).length)) :
    P Γ (fun i => Square.setBit (t i) (j' i) (u i)) := by
  refine selectList (layout ht st) (st.mono (fun _ => by simp [Square.layout]))
    (fun i a => decide (a = j' i ∨ a ∈ u i)) ?_
  intro Δ p a ha _
  refine ((ha.beq (hj.lift p)).or (ha.mem (hu.lift p) (su.lift p))).eq ?_
  intro y
  by_cases ha : a y = j' (p.get y) <;> simp [ha]

end Real
end DualColoring.Uniform.Machine
