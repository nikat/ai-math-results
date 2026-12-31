import MSSC.PackMaskKernelDonor

/-! The stationary multiplicity is the kernel size of a linear map.
Read its matrix on the basis addresses and apply the packed rank
algorithm. Neither the address space nor the list of cuts is scanned. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Masks Combinations Kron Sparse

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p)

def motionMatrix (c : v.Place) := columns v.n (v.maskMotion c) v.t

def multiplicity (c : v.Place) := 2^(v.t - Gauss.rank v.n (v.motionMatrix c) v.t)

theorem multiplicity_eq (c : v.Place) :
    (List.range (2^v.t)).countP (fun a => v.maskMotion c a == 0) = v.multiplicity c :=
  (v.maskMotion_linear c).kernel (v.maskMotion_lt c) v.t

theorem multiplicity_pos (c : v.Place) : 0 < v.multiplicity c := Nat.two_pow_pos _

theorem multiplicity_dvd (c : v.Place) : v.multiplicity c ∣ 2^v.t :=
  Nat.pow_dvd_pow 2 (Nat.sub_le ..)

theorem multiplicity_le (c : v.Place) : v.multiplicity c ≤ 2^v.t :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

variable {I : Type} {S : Scope I}

theorem Motion.read_letters {n a : I → Nat} {cs : ∀ i, p.Tests (n i)}
    (c : Letters S n cs) (input : Reads S a) :
    Reads S (fun i => letters p (cs i) (a i)) :=
  (c.pair (Letters.of_field p.L.t c.len c.size input)
    (fun j x => letter p j (unravel p.L.t x.val))).code

namespace Input

variable {v : I → Pattern p} {c : ∀ i, (v i).Place} (h : Input S v)
include h

theorem read_blocks (j : Reads S (fun i => (c i).val)) :
    Letters S (fun i => (v i).b) (fun i => (v i).blocks (c i)) := by
  have unions : Reads S (fun i => (v i).unionCount) := read_ways h.d (h.x.add h.y) h.D
  have locals : Reads S (fun i => (v i).localCount) := (Reads.const _ _).power h.b h.B
  exact Letters.of_code (v:=fun i => rightFin (leftFin (c i))) h.b h.B
    ((j.div unions).mod locals)

theorem read_front_second (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) :
    Reads S (fun i => ((v i).front (c i)).J) := by
  have unions : Reads S (fun i => (v i).unionCount) := read_ways h.d (h.x.add h.y) h.D
  have locals : Reads S (fun i => (v i).localCount) := (Reads.const _ _).power h.b h.B
  have free := read_ways (h.z.sub quota) h.i (h.Z.le fun _ => Nat.sub_le ..)
  exact read_unrank h.z quota (((j.div unions).div locals).div free) h.Z
    (fun i => (leftFin (leftFin (leftFin (c i)))).isLt)

theorem read_maskMotion (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) {a : I → Nat} (addr : Reads S a) :
    Reads S (fun i => (v i).maskMotion (c i) (a i)) := by
  have first := h.read_front_second (c:=c) quota j
  have free := first.flip h.z h.Z (fun i => ((v i).front (c i)).wJ)
  have low := (h.action addr).mod ((Reads.const _ 2).power h.z h.Z)
  have outer := low.and free h.z h.Z (fun i => ((v i).front (c i)).free_lt)
  have inner := Motion.read_letters (p:=p) (h.read_blocks (c:=c) j) (h.localCode addr)
  exact h.atMask outer (.const _ 0) (.const _ 0) inner

private theorem read_motion_view (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val))
    {J : Type} {T : Scope J} {q : J → I} (ctx : View S T q) {a : J → Nat}
    (addr : Reads T a) :
    Reads T (fun i => (v (q i)).maskMotion (c (q i)) (a i)) :=
  (h.view ctx).read_maskMotion (c:=fun i => c (q i)) (a:=a)
    (quota.view ctx) (j.view ctx) addr

theorem read_motionBasis (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) :
    Reads (S.pick (fun i => (v i).t)) (fun i => (v i.1).maskMotion (c i.1) (2^i.2.val)) := by
  have ctx := View.pick S (fun i => (v i).t)
  have bound : Poly (S.pick (fun i => (v i).t)).n (fun i => i.2.val) :=
    (h.T.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  have addr := (Reads.const _ 2).power h.t.index bound
  exact h.read_motion_view (c:=c) quota j ctx addr

theorem read_motionMatrix (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) :
    Reads S (fun i => (v i).motionMatrix (c i)) :=
  read_columns (f:=fun i => (v i).maskMotion (c i)) h.n h.t h.N h.T
    (h.read_motionBasis (c:=c) quota j)

theorem read_multiplicity (quota : Reads S (fun i => (v i).z.j))
    (j : Reads S (fun i => (c i).val)) :
    Reads S (fun i => (v i).multiplicity (c i)) := by
  have rank := Gauss.read_rank h.n (h.read_motionMatrix (c:=c) quota j) h.t h.N h.T
  exact (Reads.const _ 2).power (h.t.sub rank) (h.T.le fun _ => Nat.sub_le ..)

end Input
end MSSC.Edition2.Dense.Pattern
