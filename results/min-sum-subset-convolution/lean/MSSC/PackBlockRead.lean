import MSSC.PackBlockWord

/-! Index and input-mask generation for the actual Cartesian power.
All local lookup tables are fixed before the varying profile is read. -/
namespace MSSC.Edition2.Block.Sheet
open Kron Masks Sparse

variable {m d r : Nat} (p : Sheet m d r)
  {I : Type} {S : Scope I} {n a : I → Nat}
  {row : ∀ i, p.Rows (n i)} {j : ∀ i, p.Entries (n i)} {k : ∀ i, p.Values (n i)}
  {c : ∀ i, p.Tests (n i)}

theorem x_letters (x : Letters S n row) (u : Reads S a) (v : Letters S n j) :
    Letters S n (fun i => p.xWord (row i) (a i) (j i)) := by
  refine ⟨x.len,x.size,?_⟩
  intro U D q ctx l idx
  have adr := (Letters.of_field p.L.t x.len x.size u).finite ctx idx
  exact (((x.finite ctx idx).combine adr (fun digit code => p.x digit (unravel p.L.t code.val))).combine
      (v.finite ctx idx) (fun f i => f i)).select Fin.val

theorem z_letters (x : Letters S n row) (u : Reads S a) (v : Letters S n c) :
    Letters S n (fun i => p.zWord (row i) (a i) (c i)) := by
  refine ⟨x.len,x.size,?_⟩
  intro U D q ctx l idx
  have adr := (Letters.of_field p.L.t x.len x.size u).finite ctx idx
  exact (((x.finite ctx idx).combine adr (fun digit code => p.z (unravel p.L.t code.val) digit)).combine
      (v.finite ctx idx) (fun f i => f i)).select Fin.val

theorem y_letters (x : Letters S n k) :
    Letters S n (fun i => p.yWord (k i)) := x.map p.y

def maskX {b : Nat} (j : p.Entries b) := Little.binary (m+d) (fun i => p.wholeX (j i))
def maskY {b : Nat} (k : p.Values b) := Little.binary (m+d) (fun i => p.wholeY (k i))
def maskZ {b : Nat} (c : p.Tests b) := Little.binary (m+d) (fun i =>
    put (p.order (p.split (c i))) ((p.cell (c i)).I ^^^ (p.cell (c i)).J) (2^d-1))

theorem x_mask (v : Letters S n j) : Reads S (fun i => p.maskX (j i)) :=
  (v.map p.wholeX).code

theorem y_mask (v : Letters S n k) : Reads S (fun i => p.maskY (k i)) :=
  (v.map p.wholeY).code

theorem z_mask (v : Letters S n c) : Reads S (fun i => p.maskZ (c i)) :=
  (v.map (fun u => put (p.order (p.split u)) ((p.cell u).I ^^^ (p.cell u).J) (2^d-1))).code

end MSSC.Edition2.Block.Sheet
