import MSSC.PackSearchReadKey

/-! Extract the two digits for each block at a requested position.
Both digit spaces may vary with the key. A selected row certifies
that every required local radix is nonzero. -/
namespace MSSC.Edition2.Dense.SearchKey.Input
open Block Masks Kron Sparse Combinations Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {I J : Type} {S : Scope I} {D : Scope J}
    {q : J → I} {v : I → Pattern p} {w : ∀ i, SearchKey (v i)} (h : Input S w)

include h

theorem tile_input (ctx : View S D q) {j : ∀ i, Fin (v (q i)).b}
    (idx : Reads D fun i => (j i).val) :
    Join.Slice.Input D (fun i => (w (q i)).tile (j i)) := by
  have t := h.tile ctx (j:=j) idx
  exact ⟨t.select Join.Slice.n,t.select Join.Slice.i,t.select Join.Slice.j,
    t.select Join.Slice.l,t.select Join.Slice.d,t.select Join.Slice.k,
    Poly.const _ m,fun i => p.bound ((w (q i)).addr (j i)),fun i => ((w (q i)).inner (j i)).isLt⟩

variable (cap : p.L.need+p.L.q ≤ m)
    (x : ∀ i, (w i).L) (y : ∀ i, (w i).R)
    (idx : Reads S fun i => (x i).val) (idy : Reads S fun i => (y i).val)

include idx idy

theorem blocks :
    Letters S (fun i => (v i).b) (fun i => (w i).blocks cap (x i) (y i)) := by
  refine ⟨h.pat.b,h.pat.B,?_⟩
  intro U F b ctx j digit
  have split := h.splits.get ctx (j:=j) digit
  have inputs := h.tile_input ctx (j:=j) digit
  have lx := ((idx.div h.remaining).mod h.lhs.read_size).view ctx
  have ry := (idy.mod h.rhs.read_size).view ctx
  have xdigit := (h.lhs.grow ctx.extendsTo).read_unindex
    (fun i => rightFin (leftFin (x (b i)))) lx j digit
  have ydigit := (h.rhs.grow ctx.extendsTo).read_unindex
    (fun i => rightFin (y (b i))) ry j digit
  have localCell := inputs.read_cell
    (fun i => p.tileDim cap ((w (b i)).addr (j i)) ((w (b i)).inner (j i)))
    (fun i => (w (b i)).X (x (b i)) (j i)) (fun i => (w (b i)).Y (y (b i)) (j i))
    xdigit ydigit
  exact (split.mul (.const _ (Cell.count m p.L.need p.L.q))).add localCell

theorem head :
    Reads S fun i => ((w i).head (x i) (y i)).index.val :=
  h.front.read_cell (fun _ => rfl) (fun i => (w i).entry (x i)) (fun i => (w i).column (y i))
    ((idx.div h.remaining).div h.lhs.read_size) (idy.div h.rhs.read_size)

theorem point :
    (Reads S fun i => ((w i).place cap (x i) (y i)).val) ∧
    (Reads S fun i => ((w i).cut (x i)).val) := by
  have outer := h.head x y idx idy
  have localRank := (h.blocks cap x y idx idy).code
  have locals := (Reads.const _ p.cells).power h.pat.b h.pat.B
  have unions := read_ways h.pat.d (h.pat.x.add h.pat.y) h.pat.D
  have cuts := (Reads.const _ p.cuts).power h.pat.b h.pat.B
  have suf := Join.read_suffix h.pat.d h.pat.x h.pat.y h.pat.D
    (fun i => (w i).partner) (fun i => rightFin (x i)) h.partner (idx.mod h.remaining)
  exact ⟨(((outer.mul locals).add localRank).mul unions).add suf.1,
    (suf.2.mul cuts).add h.cuts.code⟩

end MSSC.Edition2.Dense.SearchKey.Input
