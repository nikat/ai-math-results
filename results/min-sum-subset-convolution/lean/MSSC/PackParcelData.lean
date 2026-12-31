import MSSC.PackParcelRead

/-! From the flat index to each field of a record. A numerical
feed is a pair of random-access programs for a key and a weight,
on the full set of actual input masks. -/
namespace MSSC.Edition2.Dense.Parcel
open Block Masks Sparse Kron Combinations

variable {m d r : Nat} {p : Sheet m d r} {I J : Type} {S : Scope I}
    {T : Scope J} {q : J → I} {w : I → Parcel p}

def Source (S : Scope I) (n : I → Nat) (f : I → Feed) :=
  ∀ {J : Type} {T : Scope J} {q : J → I}, View S T q →
    ∀ {i : J → Nat}, Reads T i → (∀ x, i x < 2^n (q x)) →
      Read T (fun x => (f (q x) (i x)).1) ∧ Read T (fun x => (f (q x) (i x)).2)

theorem Source.view {n : I → Nat} {f : I → Feed} (a : Source S n f) (ctx : View S T q) :
    Source T (fun i => n (q i)) (fun i => f (q i)) :=
  fun c _ r h => a (ctx.trans c) r h

theorem Source.get {n v : I → Nat} {f : I → Feed} (a : Source S n f)
    (idx : Reads S v) (ok : ∀ i, v i < 2^n i) :
    Read S (fun i => (f i (v i)).1) ∧ Read S (fun i => (f i (v i)).2) :=
  a (q:=id) ⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ idx ok

namespace Input
variable (h : Input S w) {f : I → Feed} (lookup : Source S (fun i => (w i).v.n) f)

include h lookup

theorem left {s : ∀ i, (w i).Left} (idx : Reads S (fun i => (s i).val)) :
    Fields S (fun i => (w i).v.b) (fun i => (w i).left (f i) (s i)) := by
  have u : Reads S (fun i => (w i).U (s i)) :=
    read_unrank h.task.d h.task.x (idx.mod h.X) h.task.D fun i => (rightFin (s i)).isLt
  have j : Letters S (fun i => (w i).v.b) (fun i => (w i).x (s i)) :=
    Letters.of_code (v:=fun i => rightFin (leftFin (s i))) h.task.b h.task.B ((idx.div h.X).mod h.fx)
  have pair := (idx.div h.X).div h.fx
  have a : Reads S (fun i => (w i).a (s i)) := pair.mod h.addresses
  have r : Reads S (fun i => ((w i).l (s i)).val) := pair.div h.addresses
  have e : Reads S (fun i => (w i).E (s i)) := h.donor r a fun i => ((w i).l (s i)).isLt
  have loc := h.task.first e u j
  have data := lookup.get loc fun _ => Pattern.first_lt ..
  have cnt := e.ones h.task.z h.task.Z
  have dig := h.row (k:=fun i => (w i).l (s i)) r
  have pass := cnt.ite_eq h.task.i (.const _ 1) (.const _ 0)
  refine ⟨(p.x_letters dig (h.task.localCode a) j).index_read,u,data.1,?_⟩
  apply (Read.mul pass data.2).congr
  intro i
  simp only [Parcel.left,Parcel.A]
  split <;> simp

theorem right {s : ∀ i, (w i).Right} (idx : Reads S (fun i => (s i).val)) :
    Fields S (fun i => (w i).v.b) (fun i => (w i).right (f i) (s i)) := by
  have u : Reads S (fun i => (w i).V (s i)) :=
    read_unrank h.task.d h.task.y (idx.mod h.Y) h.task.D fun i => (rightFin (s i)).isLt
  have k : Letters S (fun i => (w i).v.b) (fun i => (w i).y (s i)) :=
    Letters.of_code (v:=fun i => leftFin (s i)) h.task.b h.task.B (idx.div h.Y)
  have loc := h.task.second h.j u k
  have data := lookup.get loc fun _ => Pattern.second_lt ..
  exact ⟨(p.y_letters k).index_read,u,data.1,data.2⟩

end Input
end MSSC.Edition2.Dense.Parcel
