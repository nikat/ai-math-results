import MSSC.PackSearchKey

/-! Read the components of a correction key from its single counter.
All counts are read from the pattern, including the number of blocks.
The second outer quota is needed only for the outer slice. -/
namespace MSSC.Edition2.Dense.SearchKey
open Block Masks Kron Sparse Combinations Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {I J : Type} {S : Scope I} {D : Scope J}
    {q : J → I} {v : I → Pattern p} {w : ∀ i, SearchKey (v i)}

theorem read_count (h : Pattern.Input S v) : Reads S (fun i => count (v i)) :=
  let addresses := ((Reads.const S 2).power h.t h.T).sub (.const _ 1)
  let splits := (Reads.const S r).power h.b h.B
  let outer := (Reads.const S 2).power h.z h.Z
  let inner := (Reads.const S (2^m)).power h.b h.B
  let partners := read_ways h.d h.y h.D
  let cuts := (Reads.const S p.cuts).power h.b h.B
  (((addresses.mul splits).mul (outer.mul inner)).mul partners).mul cuts

structure Input (S : Scope I) {v : I → Pattern p} (w : ∀ i, SearchKey (v i)) : Prop where
  pat : Pattern.Input S v
  second : Reads S (fun i => (v i).z.j)
  address : Reads S (fun i => (w i).a.val)
  splits : Letters S (fun i => (v i).b) (fun i => (w i).splits)
  outer : Reads S (fun i => (w i).outer.val)
  inner : Letters S (fun i => (v i).b) (fun i => (w i).inner)
  partner : Reads S (fun i => (w i).partner.val)
  cuts : Letters S (fun i => (v i).b) (fun i => (w i).cuts)

theorem read_key (h : Pattern.Input S v) (second : Reads S (fun i => (v i).z.j))
    (j : ∀ i, Fin (count (v i))) (idx : Reads S (fun i => (j i).val)) :
    Input S (v:=v) (fun i => get (j i)) := by
  have splits := (Reads.const S r).power h.b h.B
  have outer := (Reads.const S 2).power h.z h.Z
  have inner := (Reads.const S (2^m)).power h.b h.B
  have partners := read_ways h.d h.y h.D
  have cuts := (Reads.const S p.cuts).power h.b h.B
  have k := idx.div cuts
  have u := k.div partners
  have a := u.div (outer.mul inner)
  have b := u.mod (outer.mul inner)
  exact ⟨h,second,(a.div splits).add (.const _ 1),
    Letters.of_code (v:=fun i => rightFin (leftFin (leftFin (leftFin (j i)))))
      h.b h.B (a.mod splits),b.div inner,
    Letters.of_code (v:=fun i => rightFin (rightFin (leftFin (leftFin (j i)))))
      h.b h.B (b.mod inner),k.mod partners,
    Letters.of_code (v:=fun i => rightFin (j i)) h.b h.B (idx.mod cuts)⟩

namespace Input
variable (h : Input S w)
include h

theorem front : Join.Slice.Input S (fun i => (w i).front) := by
  have last : Reads S (fun i => (v i).z.l) := by
    apply ((h.pat.z.sub h.pat.i).sub h.second).congr
    intro i
    unfold Binary.Zone.n
    omega
  exact ⟨h.pat.z,h.pat.i,h.second,last,
    (h.pat.action h.address).mod ((Reads.const _ 2).power h.pat.z h.pat.Z),
    h.outer,h.pat.Z,fun _ => Pattern.delta_lt ..,fun i => (w i).outer.isLt⟩

theorem tile (ctx : View S D q) {j : ∀ i, Fin (v (q i)).b}
    (idx : Reads D fun i => (j i).val) :
    FiniteRead D (fun i => (w (q i)).tile (j i)) := by
  have loc := Letters.of_field p.L.t h.pat.b h.pat.B (h.pat.localCode h.address)
  exact (loc.finite ctx (j:=j) idx).combine (h.inner.finite ctx (j:=j) idx)
    (fun a k => p.tile (unravel p.L.t a.val) k)

theorem lhs : Radix.Input S (n:=fun i => (v i).b) (fun i => (w i).lhs) (2^m) :=
  ⟨h.pat.b,h.pat.B,
    (h.tile (View.pick S (fun i => (v i).b)) (j:=fun a => a.2)
      h.pat.b.index).select Join.Slice.left,
    fun i k => p.tileLeftLe ((w i).addr k) ((w i).inner k)⟩

theorem rhs : Radix.Input S (n:=fun i => (v i).b) (fun i => (w i).rhs) (2^m) :=
  ⟨h.pat.b,h.pat.B,
    (h.tile (View.pick S (fun i => (v i).b)) (j:=fun a => a.2)
      h.pat.b.index).select Join.Slice.right,
    fun i k => p.tileRightLe ((w i).addr k) ((w i).inner k)⟩

theorem remaining : Reads S (fun i => ways ((v i).D-(v i).Y) (v i).X) :=
  read_ways (h.pat.d.sub h.pat.y) h.pat.x (h.pat.D.le fun _ => Nat.sub_le ..)

theorem left : Reads S (fun i => (w i).left) :=
  (h.front.left.mul h.lhs.read_size).mul h.remaining

theorem right : Reads S (fun i => (w i).right) :=
  h.front.right.mul h.rhs.read_size

end Input
end MSSC.Edition2.Dense.SearchKey
