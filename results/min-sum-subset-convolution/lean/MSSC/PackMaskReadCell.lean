import MSSC.PackMaskKernel

/-! Read the input and destination masks at a global cell, also before
the address is tested for activity. The rank of a cell or a cut
suffices to extract all the component ranks. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Masks Kron Sparse Combinations

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}

theorem source_letters {n a : I → Nat} {cs : ∀ i, p.Tests (n i)}
    {us : ∀ i, p.Cuts (n i)} (c : Letters S n cs) (u : Letters S n us)
    (addr : Reads S a) :
    Letters S n (fun i => p.source (a i) (cs i) (us i)) := by
  have h := (c.pair u pairFin).pair (Letters.of_field p.L.t c.len c.size addr)
    (fun j x => p.X (unravel p.L.t x.val) (leftFin j) (rightFin j))
  simp only [leftFin_pairFin,rightFin_pairFin] at h
  exact h

namespace Input

variable {v : I → Pattern p} {c : ∀ i, (v i).Place} {u : ∀ i, (v i).Part}
    {a : ∀ i, (v i).Address} (h : Input S v)
include h

theorem read_front_first (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) :
    Reads S (fun i => ((v i).front (c i)).I) := by
  have unions : Reads S (fun i => (v i).unionCount) := read_ways h.d (h.x.add h.y) h.D
  have locals : Reads S (fun i => (v i).localCount) := (Reads.const _ _).power h.b h.B
  have w := h.z.sub quota
  have W := h.Z.le (b:=fun i => (v i).z.n-(v i).z.j) (fun _ => Nat.sub_le ..)
  have idx := ((j.div unions).div locals).mod (read_ways w h.i W)
  have code := read_unrank w h.i idx W (fun i => (rightFin (leftFin (leftFin (c i)))).isLt)
  have free := (h.read_front_second (c:=c) quota j).flip h.z h.Z
    (fun i => ((v i).front (c i)).wJ)
  exact h.z.scatter free code h.Z

theorem read_unionMask (j : Reads S (fun i => (c i).val)) :
    Reads S (fun i => (v i).unionMask (c i)) :=
  read_unrank h.d (h.x.add h.y) (j.mod (read_ways h.d (h.x.add h.y) h.D)) h.D
    (fun i => (rightFin (c i)).isLt)

theorem read_localCuts (idx : Reads S (fun i => (u i).val)) :
    Letters S (fun i => (v i).b) (fun i => (v i).localCuts (u i)) :=
  Letters.of_code (v:=fun i => rightFin (u i)) h.b h.B
    (idx.mod ((Reads.const _ p.cuts).power h.b h.B))

theorem read_U (j : Reads S (fun i => (c i).val)) (idx : Reads S (fun i => (u i).val)) :
    Reads S (fun i => (v i).U (c i) (u i)) := by
  have pos := idx.div ((Reads.const _ p.cuts).power h.b h.B)
  apply read_pick h.d (h.read_unionMask (c:=c) j) h.x pos h.D
  intro i
  rw [(v i).union_count]
  exact (leftFin (u i)).isLt

theorem read_V (j : Reads S (fun i => (c i).val)) (idx : Reads S (fun i => (u i).val)) :
    Reads S (fun i => (v i).V (c i) (u i)) :=
  (h.read_unionMask (c:=c) j).xor (h.read_U (c:=c) (u:=u) j idx) h.d h.D
    (fun i => (v i).union_lt _) (fun i => ((v i).fits (c i) (u i)).1)

theorem read_T (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) :
    Reads S (fun i => (v i).T (c i)) :=
  h.third (h.read_front_first (c:=c) quota j) (h.read_front_second (c:=c) quota j)
    (h.read_unionMask (c:=c) j) (fun i => ((v i).front _).wI)
    (fun i => ((v i).front _).wJ) (h.read_blocks (c:=c) j)

theorem read_A (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) (idx : Reads S (fun i => (u i).val)) :
    Reads S (fun i => (v i).A (c i) (u i)) :=
  h.first (h.read_front_first (c:=c) quota j) (h.read_U (c:=c) (u:=u) j idx)
    (source_letters (p:=p) (h.read_blocks (c:=c) j) (h.read_localCuts (u:=u) idx) (.const _ 0))

theorem read_B (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) (idx : Reads S (fun i => (u i).val)) :
    Reads S (fun i => (v i).B (c i) (u i)) :=
  h.second (h.read_front_second (c:=c) quota j) (h.read_V (c:=c) (u:=u) j idx)
    ((h.read_blocks (c:=c) j).pair (h.read_localCuts (u:=u) idx) p.Y)

theorem read_donor (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) (idx : Reads S (fun i => (u i).val))
    (adr : Reads S (fun i => (a i).val)) :
    Reads S (fun i => (v i).donor (c i) (a i) (u i)) := by
  have free := (h.read_front_second (c:=c) quota j).flip h.z h.Z
    (fun i => ((v i).front (c i)).wJ)
  have low := (h.action adr).mod ((Reads.const _ 2).power h.z h.Z)
  have outer := low.and free h.z h.Z (fun i => ((v i).front (c i)).free_lt)
  have phys := (h.read_front_first (c:=c) quota j).xor outer h.z h.Z
    (fun i => ((v i).front (c i)).wI) (fun i => Join.change_lt ((v i).front (c i)).wJ _)
  exact h.first phys (h.read_U (c:=c) (u:=u) j idx)
    (source_letters (p:=p) (h.read_blocks (c:=c) j) (h.read_localCuts (u:=u) idx)
      (h.localCode adr))

end Input
end MSSC.Edition2.Dense.Pattern
