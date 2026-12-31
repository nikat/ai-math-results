import MSSC.PackBlockCell

/-! Exact support and inverse suffix cuts for any Cartesian power
of the letter, including the empty power. -/
namespace MSSC.Edition2.Block.Sheet
open Mask Kron Masks

variable {m d r n : Nat} (p : Sheet m d r)
abbrev Rows (n : Nat) := Word p.L.R n
abbrev Entries (n : Nat) := Word p.L.xs.length n
abbrev Values (n : Nat) := Word p.L.ys.length n
abbrev Tests (n : Nat) := Word p.cells n
abbrev Cuts (n : Nat) := Word p.cuts n

def xWord (row : p.Rows n) (a : Nat) (j : p.Entries n) : Word p.A n :=
  fun i => p.x (row i) (Little.addr p.L.t a i) (j i)
def yWord (k : p.Values n) : Word p.B n := fun i => p.y (k i)
def zWord (row : p.Rows n) (g : Nat) (c : p.Tests n) : Word p.C n :=
  fun i => p.z (Little.addr p.L.t g i) (row i) (c i)

def source (a : Nat) (c : p.Tests n) (b : p.Cuts n) : p.Entries n :=
  fun i => p.X (Little.addr p.L.t a i) (c i) (b i)
def partner (c : p.Tests n) (b : p.Cuts n) : p.Values n :=
  fun i => p.Y (c i) (b i)
def accepts (a : Nat) (c : p.Tests n) :=
  ∀ i, ones m (p.E (Little.addr p.L.t a i) (c i)) = p.L.need
def term (row row' : p.Rows n) (g a : Nat) (j : p.Entries n) (k : p.Values n)
    (c : p.Tests n) :=
  Tensor.product n (fun i =>
    p.L.T.tensor (p.xWord row (g ^^^ a) j i) (p.yWord k i) (p.zWord row' g c i))

variable {p} (f : p.Format)
include f

theorem source_inj {a : Nat} {c : p.Tests n} (h : p.accepts a c)
    {b b' : p.Cuts n} (e : p.source a c b = p.source a c b') : b = b' := by
  funext i
  apply Fin.ext
  rw [← cut_id f (h i) (b i),← cut_id f (h i) (b' i)]
  exact congrArg (p.cut (c i)) (congrFun e i)

theorem term_one (row row' : p.Rows n) (g a : Nat) (j : p.Entries n) (k : p.Values n)
    (c : p.Tests n) :
    p.term row row' g a j k c = 1 ↔
    row = row' ∧ p.accepts a c ∧ ∃ b : p.Cuts n, p.source a c b = j ∧ p.partner c b = k := by
  rw [term,p.L.T.product_one]
  simp only [xWord,yWord,zWord,Little.addr_xor,coefficient f]
  constructor
  · intro h
    have choices (i : Fin n) := (h i).2.2
    obtain ⟨b,ok⟩ := Classical.axiomOfChoice choices
    exact ⟨funext fun i => (h i).1,fun i => (h i).2.1,b,funext fun i => (ok i).1,
      funext fun i => (ok i).2⟩
  · rintro ⟨rfl,wt,b,rfl,rfl⟩ i
    exact ⟨rfl,wt i,b i,rfl,rfl⟩

omit f in
theorem term_binary (row row' : p.Rows n) (g a : Nat) (j : p.Entries n) (k : p.Values n)
    (c : p.Tests n) :
    p.term row row' g a j k c = 0 ∨ p.term row row' g a j k c = 1 := by
  rw [term,p.L.T.product_eq]
  split <;> simp

end MSSC.Edition2.Block.Sheet
