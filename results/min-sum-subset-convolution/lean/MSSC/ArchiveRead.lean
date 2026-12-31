import MSSC.MountSetup

/-! The moving table records its workspace pointer in the third word
of every map header. The separate word at root minus six depends only
on the cell capacity and the number of open keys. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK

variable {n β k q i j J H W : Nat} {f g h : Table n}
    {R : Nat → Prop} {v : Mem} {ps : List (Part n)} {A : Plan n}

theorem genuine_cap_eq (p : Part n) (β k : Nat) (f g h : Table n) :
    (p.genuine β k f g h).cap = p.plan.capacity p.field * p.keys.length := by
  change p.plan.capacity p.field * p.active.length = _
  have eq := keyCount_eq [p]
  simp only [keyCount,active,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at eq
  rw [eq]

private theorem root_low {p : Part n} {x a b : Nat}
    (rd : Located p β k f g h q i j H W R v x a b) : 135*2^n < x-6 := by
  have lo := rd.low
  have mid := rd.mid
  have sep := rd.sep
  have pos := Nat.two_pow_pos (p.maps i).bits
  unfold offset at sep
  omega

variable (tables : BundleK.Tables ps β k f g h q J H W R v A.root) (hi : i < J)

include tables hi

theorem read (work : ∀ p ∈ ps, v (A.root p-offset (J-1-i)-2) = A.work p) :
    ∀ p ∈ ps, ∃ a, Located p β k f g h q i (J-1-i) H W R v (A.root p) a (A.work p) := by
  intro p hp
  obtain ⟨a,b,rd⟩ := tables p hp i hi
  have eq : A.work p = b :=
    Int.ofNat_inj.mp ((work p hp).symm.trans rd.params.2.2.1)
  rw [eq]
  exact ⟨a,rd⟩

theorem cap (kept : ∀ p ∈ ps, R (A.root p-6))
    (data : ∀ p ∈ ps, v (A.root p-6) = ↑(p.plan.capacity p.field * p.keys.length : Nat)) :
    ∀ p ∈ ps, fixed R (A.root p-6) ∧ v (A.root p-6) = (p.genuine β k f g h).cap := by
  intro p hp
  obtain ⟨_,_,rd⟩ := tables p hp i hi
  have lo := root_low rd
  have pos := Nat.two_pow_pos n
  exact ⟨⟨kept p hp,by omega⟩,by rw [genuine_cap_eq,data p hp]⟩

end MSSC.RAM.Flow.MountK.Plan
