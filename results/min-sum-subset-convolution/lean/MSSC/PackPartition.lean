import MSSC.PackCoreTable

/-! A task asks for three ordinary regions and a number of copies of
one fixed letter H. The frozen set is represented by the third region
with a monochromatic type. -/
namespace MSSC.Edition2.Rows
open Covering

structure Task where
  g : Word
  y : Word
  z : Word
  b : Nat

namespace Task

variable (a v : Task) (H : Word)

def shape : Shape := a.g :: a.y :: a.z :: List.replicate a.b H

def all : Word := (a.shape H).flatten

def size := (a.all H).length

def fee := partCount (a.shape H)

def join := Task.mk (a.g++v.g) (a.y++v.y) (a.z++v.z) (a.b+v.b)

def copies (s : Nat) := Task.mk (repeatWord s a.g) (repeatWord s a.y) (repeatWord s a.z) (s*a.b)

def rest := Task.mk (minus a.g v.g) (minus a.y v.y) (minus a.z v.z) (a.b-v.b)

def Le := Below a.g v.g ∧ Below a.y v.y ∧ Below a.z v.z ∧ a.b ≤ v.b

def Same := a.g.Perm v.g ∧ a.y.Perm v.y ∧ a.z.Perm v.z ∧ a.b = v.b

theorem counts (c : Tint) :
    (a.all H).count c = a.g.count c + a.y.count c + a.z.count c + a.b*H.count c := by
  simp only [all,shape,List.flatten_cons,List.count_append,List.count_flatten,
    List.map_replicate,List.sum_replicate_nat]
  omega

theorem sizes : a.size H = a.g.length + a.y.length + a.z.length + a.b*H.length := by
  simp only [size,all,shape,List.flatten_cons,List.length_append,List.length_flatten,
    List.map_replicate,List.sum_replicate_nat]
  omega

theorem fees : a.fee H = classCount a.g * classCount a.y * classCount a.z * classCount H ^ a.b := by
  rw [fee,shape,partCount,partCount,partCount,part_repeat]
  ac_rfl

theorem repeat_size (s : Nat) : (a.copies s).size H = s*a.size H := by
  rw [sizes,sizes]
  simp only [copies,repeat_length,Nat.mul_add,Nat.mul_assoc]

theorem repeat_total (s : Nat) : ((a.copies s).all H).Perm (repeatWord s (a.all H)) := by
  apply List.perm_iff_count.mpr
  intro c
  rw [counts,repeat_count,counts]
  simp only [copies,repeat_count,Nat.mul_add,Nat.mul_assoc]

theorem repeat_same (s : Nat) :
    (a.join (a.copies s)).Same (a.copies (s+1)) := by
  simp only [Same,join,copies,repeatWord,List.replicate_succ,List.flatten_cons,Nat.succ_mul]
  exact ⟨.refl _,.refl _,.refl _,Nat.add_comm ..⟩

theorem join_size : (a.join v).size H = a.size H + v.size H := by
  simp only [sizes,join,List.length_append,Nat.add_mul]
  omega

theorem join_total : ((a.join v).all H).Perm (a.all H ++ v.all H) := by
  apply List.perm_iff_count.mpr
  intro c
  rw [counts,List.count_append,counts,counts]
  simp only [join,List.count_append,Nat.add_mul]
  omega

variable {a v}

theorem Le.total (le : a.Le v) : Below (a.all H) (v.all H) := by
  intro c
  rw [counts,counts]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le.1 c) (le.2.1 c)) (le.2.2.1 c))
    (Nat.mul_le_mul_right _ le.2.2.2)

theorem Le.complete (le : a.Le v) : (a.join (v.rest a)).Same v :=
  ⟨(minus_perm le.1).symm,(minus_perm le.2.1).symm,(minus_perm le.2.2.1).symm,
    Nat.add_sub_of_le le.2.2.2⟩

theorem Same.total (eq : a.Same v) : (a.all H).Perm (v.all H) := by
  apply List.perm_iff_count.mpr
  intro c
  rw [counts,counts,eq.1.count_eq,eq.2.1.count_eq,eq.2.2.1.count_eq,eq.2.2.2]

theorem Le.parts (le : a.Le v) : (a.all H ++ (v.rest a).all H).Perm (v.all H) :=
  (a.join_total _ H).symm.trans (le.complete.total H)

theorem Le.difference (le : a.Le v) : (v.rest a).size H = v.size H - a.size H := by
  have eq := (le.parts H).length_eq
  rw [List.length_append] at eq
  unfold size
  omega

end Task
end MSSC.Edition2.Rows
