import DualColoring.BoundedVM

namespace DualColoring.Uniform.Bounded.VM
open Machine (Val Op put)
open Heap

variable {w : Nat}

def Walk (n k : Word w) (s t : State w) (cap : Nat) : Prop :=
  ∃ j, j ≤ cap ∧ execute n k j s = t

variable {n k : Word w} {i j : Nat} {s t u : State w} {b : Bool}

theorem execute_add (n k : Word w) (i j : Nat) (s : State w) :
    execute n k (i+j) s = execute n k j (execute n k i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add,execute]
  | succ i ih => rw [Nat.succ_add,execute,execute,ih]

theorem Walk.trans (h : Walk n k s t i) (g : Walk n k t u j) :
    Walk n k s u (i+j) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨c,hc,f⟩ := g
  exact ⟨a+c,Nat.add_le_add ha hc,by rw [execute_add,e,f]⟩

theorem Walk.mono (h : Walk n k s t i) (he : i ≤ j) : Walk n k s t j := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,Nat.le_trans ha he,e⟩

theorem step (n k : Word w) (s : State w) : Walk n k s (next n k s) 1 :=
  ⟨1,Nat.le_refl _,rfl⟩

theorem Walk.before (h : Walk n k t u i) (e : next n k s = t) :
    Walk n k s u (1+i) := (step n k s).trans (e.symm ▸ h)

theorem Walk.after (h : Walk n k s t i) : Walk n k s (next n k t) (i+1) :=
  h.trans (step _ _ _)

theorem Walk.finish {S : Store w} {v : Handle w} (h : Walk n k s (.ret S v []) i) (he : i ≤ j) :
    execute n k j s = .ret S v [] := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans ha he)
  rw [execute_add,e]
  clear he
  induction c with
  | zero => rfl
  | succ c ih => exact ih


structure Progress (S T : Store w) (cost : Nat) : Prop extends Growth S T where
  fresh : Fresh T
  top_le : T.top.val ≤ S.top.val + 2*cost

def Fits (n : Word w) : {b : Bool} → Code b → Prop
  | _, .arg => True
  | _, .lit i => i < 2^w
  | _, .bound d => (n.val+2)^d < 2^w
  | _, .calc _ x y z => Fits n x ∧ Fits n y ∧ Fits n z
  | _, .up x => Fits n x
  | _, .use x f => Fits n x ∧ Fits n f
  | _, .save x f => Fits n x ∧ Fits n f
  | _, .build _ x f => Fits n x ∧ Fits n f
  | _, .map _ x f => Fits n x ∧ Fits n f
  | _, .fold _ x z f => Fits n x ∧ Fits n z ∧ Fits n f
  | _, .dense t f => Fits n t ∧ Fits n f

def Sim (n k : Word w) (c : Code b) : Prop :=
  Fits n c → 2^k.val < 2^w →
  ∀ {S : Store w} {x : Handle w} {s : Val}, Heap.Rep S x s → Fresh S →
    S.top.val + 2 * c.rate n.val k.val < 2^w → ∀ r : Stack w,
    ∃ T y, Walk n k (.enter S c x r) (.ret T y r) (c.rate n.val k.val) ∧
      Progress S T (c.rate n.val k.val) ∧ Heap.Rep T y (c.run n.val k.val s)

inductive From (S : Store w) : Feed w → Source → Prop where
  | indices (len : Nat) : From S .indices (.indices len)
  | data {x u} (h : Heap.Rep S x u) : From S (.data x) (.data u)
  | reduce {x u} (h : Heap.Rep S x u) : From S (.reduce x) (.reduce u)
  | bits (t : Word w) (h : 2^t.val < 2^w) : From S (.bits t) (.bits t.val)

end DualColoring.Uniform.Bounded.VM
