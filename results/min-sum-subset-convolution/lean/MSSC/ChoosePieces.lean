import MSSC.ChooseRows

/-! A mixed-radix index enumerates independent quota choices. The
first piece varies fastest. Equal sums keep their multiplicities. -/
namespace MSSC.Covering.Quota

structure Piece where
  weights : List Nat
  need : Nat

def Piece.count (p : Piece) := ways p.weights.length p.need

def volume : List Piece → Nat
  | [] => 1
  | p::ps => p.count * volume ps

def width : List Piece → Nat
  | [] => 0
  | p::ps => p.weights.length + width ps

def mass : List Piece → Nat
  | [] => 0
  | p::ps => p.weights.sum + mass ps

@[simp] theorem volume_nil : volume [] = 1 := rfl
@[simp] theorem width_nil : width [] = 0 := rfl
@[simp] theorem mass_nil : mass [] = 0 := rfl

@[simp] theorem volume_cons (p : Piece) (ps : List Piece) :
    volume (p::ps) = p.count * volume ps := rfl
@[simp] theorem width_cons (p : Piece) (ps : List Piece) :
    width (p::ps) = p.weights.length + width ps := rfl
@[simp] theorem mass_cons (p : Piece) (ps : List Piece) :
    mass (p::ps) = p.weights.sum + mass ps := rfl

theorem volume_le (ps : List Piece) : volume ps ≤ 2^width ps := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih =>
    rw [volume_cons,width_cons,Nat.pow_add]
    exact Nat.mul_le_mul (ways_le _ _) ih

def unrank : List Piece → Nat → Nat
  | [], _ => 0
  | p::ps, q => (select p.weights p.need (q % p.count)).sum + unrank ps (q / p.count)

private theorem sum_sublist {xs ys : List Nat} (sub : ys.Sublist xs) :
    ys.sum ≤ xs.sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => rw [List.sum_cons]; exact Nat.le_trans ih (Nat.le_add_left ..)
  | cons_cons a _ ih => rw [List.sum_cons,List.sum_cons]; exact Nat.add_le_add_left ih a

theorem select_le {xs : List Nat} {h q : Nat} (lt : q < ways xs.length h) :
    (select xs h q).sum ≤ xs.sum := by
  rw [select_eq_getElem lt]
  exact sum_sublist (mem_rows.mp (List.getElem_mem ..)).1

theorem unrank_le {ps : List Piece} {q : Nat} (lt : q < volume ps) :
    unrank ps q ≤ mass ps := by
  induction ps generalizing q with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [volume_cons] at lt
    have pos : 0 < p.count := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    exact Nat.add_le_add (select_le (Nat.mod_lt _ pos)) (ih (Nat.div_lt_of_lt_mul lt))

/-- List of all sums in the Cartesian product of the per-piece rows. -/
def sumProducts : List Piece → List Nat
  | [] => [0]
  | p::ps => (sumProducts ps).flatMap fun t =>
      (rows p.weights p.need).map fun xs => xs.sum + t

private theorem map_blocks {α : Type} (c n : Nat) (f : Nat → Nat → α) :
    (List.range (c*n)).map (fun q => f (q%c) (q/c)) =
      (List.range n).flatMap (fun j => (List.range c).map (fun i => f i j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,List.map_append,ih,List.range_succ,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp hi
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    simp only [Function.comp_apply,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,
      Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]

theorem map_unrank (ps : List Piece) :
    (List.range (volume ps)).map (unrank ps) = sumProducts ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [sumProducts,← ih,List.flatMap_map,volume_cons]
    have choices : (rows p.weights p.need) = (List.range p.count).map
        (select p.weights p.need) := (map_select _ _).symm
    simp only [choices,List.map_map,Function.comp_def]
    exact map_blocks p.count (volume ps) (fun i j =>
      (select p.weights p.need i).sum + unrank ps j)

theorem sumProducts_length (ps : List Piece) : (sumProducts ps).length = volume ps := by
  rw [← map_unrank,List.length_map,List.length_range]

end MSSC.Covering.Quota
