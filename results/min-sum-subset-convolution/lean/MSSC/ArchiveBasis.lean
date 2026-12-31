import MSSC.MountTape

/-! Split parameters independent of the input tables. Both streams
run in increasing stage order, while the reader indexes headers by the
number of stages remaining after the current one. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK

variable {n d : Nat} {v : Mem} (p : Part n) (J start : Nat)
    (a : Nat → Nat) (work : Nat)

private theorem split_blocks (f : Nat → List Nat) {i : Nat} (hi : i < J) :
    ∃ tail, (List.range J).flatMap f =
      (List.range i).flatMap f ++ (f i ++ tail) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ J from hi)
  rw [eq,List.range_add,List.range_succ,List.flatMap_append,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  exact ⟨_,rfl⟩

private theorem read_block (f : Nat → List Nat)
    (tape : QuotaK.Tape v start ((List.range J).flatMap f)) {i : Nat} (hi : i < J) :
    QuotaK.Tape v (start+((List.range i).flatMap f).length) (f i) := by
  obtain ⟨tail,eq⟩ := split_blocks J f hi
  rw [eq,ShiftK.tape_append_iff,ShiftK.tape_append_iff] at tape
  exact tape.2.1

def bases := (List.range J).flatMap fun i => ShiftK.basis (p.stage i).D

def basisPtr (i : Nat) := start+(bases p i).length

theorem bases_length :
    (bases p J).length = ((List.range J).map fun i => (p.maps i).bits).sum := by
  simp only [bases,List.length_flatMap,ShiftK.basis_length]
  rfl

theorem bases_tape (tape : QuotaK.Tape v start (bases p J)) (i : Nat) (hi : i < J) :
    QuotaK.Tape v (basisPtr p start i) (ShiftK.basis (p.stage i).D) :=
  read_block J start (fun k => ShiftK.basis (p.stage k).D) tape hi

theorem basisPtr_bounds (i : Nat) (hi : i < J) :
    start ≤ basisPtr p start i ∧
    basisPtr p start i+(p.maps i).bits ≤ start+(bases p J).length := by
  obtain ⟨tail,eq⟩ := split_blocks J (fun k => ShiftK.basis (p.stage k).D) hi
  change bases p J = bases p i ++ (ShiftK.basis (p.stage i).D ++ tail) at eq
  rw [eq,List.length_append,List.length_append,ShiftK.basis_length,
    show (p.stage i).D.bits = (p.maps i).bits from rfl,basisPtr]
  omega

theorem bases_lt : ∀ y ∈ bases p J, y < 2^n := by
  intro y hy
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp hy
  exact ShiftK.basis_lt _ y hit

def capacity (i : Nat) :=
  ((p.plan.probes p.field p.opened p.maps).map fun x =>
    ((x.masks i).allMoves p.plan.r x.cuts).length).sum

theorem capacity_eq (β k : Nat) (f g h : Table n) (i : Nat) :
    capacity p i = (p.pool β k f g h i).cap := by
  change _ = ((p.plan.probes p.field p.opened p.maps).flatMap
    (ProbeCell.extras p.plan.r (p.plan.encoder β k f g h) i)).length
  simp only [capacity,List.length_flatMap,ProbeCell.extras,List.length_map]

def entry (i : Nat) := [capacity p i,work,(p.maps i).bits,a i]

def headers := (List.range J).flatMap (entry p a work)

theorem headers_length : (headers p J a work).length = 4*J := by
  rw [headers,List.length_flatMap]
  change ((List.range J).map fun _ => 4).sum = _
  rw [List.map_const',List.sum_replicate_nat,List.length_range,Nat.mul_comm]

theorem headers_tape (β k : Nat) (f g h : Table n)
    (lo : offset (J-1)+3 ≤ d)
    (tape : QuotaK.Tape v (d-offset (J-1)-3) (headers p J a work))
    (i : Nat) (hi : i < J) :
    params v d (J-1-i) (a i) (p.maps i).bits work (p.pool β k f g h i).cap := by
  have row : QuotaK.Tape v (d-offset (J-1)-3+(headers p i a work).length) (entry p a work i) :=
    read_block J _ _ tape hi
  rw [headers_length,entry,capacity_eq p β k f g h] at row
  obtain ⟨cap,ptr,bits,base,_⟩ := row
  have atIndex {b c w : Nat} (read : v b = w) (eq : c = b) : v c = w := eq.symm ▸ read
  unfold params
  unfold offset at *
  exact ⟨atIndex base (by omega),atIndex bits (by omega),atIndex ptr (by omega),
    atIndex cap (by omega)⟩

theorem headers_tape_j (β k : Nat) (f g h : Table n)
    (lo : offset (J-1)+3 ≤ d)
    (tape : QuotaK.Tape v (d-offset (J-1)-3) (headers p J a work))
    (j : Nat) (hj : j < J) :
    params v d j (a (J-1-j)) (p.maps (J-1-j)).bits work (p.pool β k f g h (J-1-j)).cap := by
  have row := headers_tape p J a work β k f g h lo tape (J-1-j) (by omega)
  rwa [show J-1-(J-1-j) = j by omega] at row

theorem bases_fit {W : Nat} (bits : n+2 ≤ W) :
    ∀ y ∈ bases p J, Data W (y : Int) :=
  fun y hy => ShiftK.fit bits (Nat.le_of_lt (bases_lt p J y hy))

theorem headers_fit {H W : Nat} (last : Addr H W work)
    (mid : ∀ i < J, a i+(p.maps i).bits ≤ work)
    (bits : ∀ i < J, (p.maps i).bits+2*n+2 ≤ W) :
    ∀ y ∈ headers p J a work, Data W (y : Int) := by
  intro y hy
  obtain ⟨i,mem,t⟩ := List.mem_flatMap.mp hy
  have hi := List.mem_range.mp mem
  have room := mid i hi
  simp only [entry,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl | other
  · let z : Table n := fun _ => 0
    rw [capacity_eq p 0 0 z z z i]
    exact ShiftK.fit (bits i hi) (moving_cap_le p.plan p.field p.opened p.maps 0 0 z z z i)
  · exact (last.down (j:=y) (by omega)).data

end MSSC.RAM.Flow.ArchiveK
