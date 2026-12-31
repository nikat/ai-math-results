import MSSC.PackKept

/-! Concatenating the three ordinary regions separately preserves
their type constraints. Letter blocks keep their entire order. -/
namespace MSSC.Edition2.Rows
open Covering

theorem weave {α : Type} (a b c d : List α) :
    ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  have h := (List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d
  simpa only [List.append_assoc] using h.append_left a

theorem replicate_add {α : Type} (a : α) (m n : Nat) :
    List.replicate (m+n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

structure Pieces where
  g : List Nat
  y : List Nat
  z : List Nat
  blocks : List Nat

namespace Pieces
variable (u v : Pieces)

def order := u.g ++ (u.y ++ (u.z ++ u.blocks))

def join := Pieces.mk (u.g++v.g) (u.y++v.y) (u.z++v.z) (u.blocks++v.blocks)

def cut (a : Task) (p : List Nat) : Pieces :=
  let x := p.drop a.g.length
  let y := x.drop a.y.length
  ⟨p.take a.g.length,x.take a.y.length,y.take a.z.length,y.drop a.z.length⟩

theorem cut_order (a : Task) (p : List Nat) : (cut a p).order = p := by
  simp only [order,cut,List.take_append_drop]

theorem join_order : (u.join v).order.Perm (u.order++v.order) := by
  let a := u.z++u.blocks
  let b := v.z++v.blocks
  have h := weave u.z v.z u.blocks v.blocks
  have k := (h.append_left (u.y++v.y)).trans (weave u.y v.y a b)
  exact (k.append_left (u.g++v.g)).trans (weave u.g v.g (u.y++a) (v.y++b))

def Good (a : Task) (H : Word) (f : Nat → Tint) :=
  (u.g.map f).Perm a.g ∧ (u.y.map f).Perm a.y ∧ (u.z.map f).Perm a.z ∧
    Arranged (List.replicate a.b H) (u.blocks.map f)

variable {u v} {a b : Task} {H : Word} {f : Nat → Tint}

theorem Good.order (ok : u.Good a H f) :
    Arranged (a.shape H) (u.order.map f) := by
  rw [Pieces.order,List.map_append,List.map_append,List.map_append]
  exact ⟨_,_,rfl,ok.1,_,_,rfl,ok.2.1,_,_,rfl,ok.2.2.1,ok.2.2.2⟩

theorem good_cut {p : List Nat} (ok : Arranged (a.shape H) (p.map f)) :
    (cut a p).Good a H f := by
  simp only [Task.shape,Tier.arranged_cons,← List.map_take,← List.map_drop] at ok
  exact ok

theorem Good.same (ok : u.Good a H f) (e : a.Same b) : u.Good b H f :=
  ⟨ok.1.trans e.1,ok.2.1.trans e.2.1,ok.2.2.1.trans e.2.2.1,by rw [← e.2.2.2]; exact ok.2.2.2⟩

theorem Good.join (ok : u.Good a H f) (hit : v.Good b H f) :
    (u.join v).Good (a.join b) H f := by
  simp only [Good,Pieces.join,Task.join,List.map_append,replicate_add]
  exact ⟨ok.1.append hit.1,ok.2.1.append hit.2.1,ok.2.2.1.append hit.2.2.1,
    arranged_append ok.2.2.2 hit.2.2.2⟩

def collect (xs : List Pieces) := Pieces.mk (xs.flatMap g) (xs.flatMap y)
  (xs.flatMap z) (xs.flatMap blocks)

theorem collect_cons (x : Pieces) (xs : List Pieces) :
    collect (x::xs) = x.join (collect xs) := rfl

theorem collect_order (xs : List Pieces) : (collect xs).order.Perm (xs.flatMap order) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [collect_cons]
    exact (join_order ..).trans (ih.append_left x.order)

theorem collect_good {xs : List Pieces} (ok : ∀ u ∈ xs, u.Good a H f) :
    (collect xs).Good (a.copies xs.length) H f := by
  induction xs with
  | nil =>
    simp only [Good,collect,List.flatMap_nil,List.map_nil,Task.copies,repeatWord,
      List.length_nil,List.replicate_zero,List.flatten_nil,Nat.zero_mul]
    exact ⟨.nil,.nil,.nil,rfl⟩
  | cons x xs ih =>
    rw [collect_cons]
    exact ((ok x List.mem_cons_self).join
      (ih (fun u h => ok u (List.mem_cons_of_mem _ h)))).same (a.repeat_same _)

end Pieces
end MSSC.Edition2.Rows
