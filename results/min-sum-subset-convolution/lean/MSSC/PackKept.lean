import MSSC.PackCoreSize

/-! A binary mask names a subsequence of retained columns. Independently
of its bits we keep exactly s of them. For every colouring a choice of
shifts and bits makes all those columns fit the common table. -/
namespace MSSC.Edition2.Rows
open Covering

def front (q : Nat) (cut : Nat → Bool) :=
  (List.range q).filter (fun j => !cut j) ++ (List.range q).filter cut

theorem front_perm (q : Nat) (cut : Nat → Bool) : (front q cut).Perm (List.range q) :=
  List.perm_append_comm.trans (List.filter_append_perm cut _)

theorem front_length (q : Nat) (cut : Nat → Bool) : (front q cut).length = q :=
  (front_perm q cut).length_eq.trans List.length_range

theorem filter_range (q : Nat) (u : Nat → Bool) :
    ((List.range q).filter u).length = nsum (fun j => (u j).toNat) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,nsum]
    cases h : u q <;> simp [h]

theorem front_good (q s : Nat) (cut : Nat → Bool)
    (budget : s+nsum (fun j => (cut j).toNat) q ≤ q)
    (j : Nat) (mem : j ∈ (front q cut).take s) : cut j = false := by
  have e := front_length q cut
  rw [front,List.length_append,filter_range q cut] at e
  rw [front,List.take_append_of_le_length (by omega)] at mem
  simpa only [Bool.not_eq_true'] using (List.mem_filter.mp (List.mem_of_mem_take mem)).2

structure Deck where
  t : Task
  H : Word
  R : Nat
  q : Nat
  D : Nat
  pos : 0 < q
  dev : 0 < D
  lo : R*q ≤ t.size H
  hi : t.size H < R*q+q

namespace Deck
variable (d : Deck)

def n := d.t.size d.H
def s := d.q - d.R*d.q/d.D^2
def core := d.t.core d.q d.D
def D0 := d.R-d.core.size d.H
def used := d.core.copies d.s
def extra := d.t.rest d.used
def E := d.n - d.s*d.core.size d.H
def menu := table (d.core.shape d.H) d.D0

theorem kept : d.s ≤ d.q := Nat.sub_le ..

theorem good_size : d.core.size d.H ≤ d.R := d.t.core_fits d.H d.pos d.hi

theorem menu_size : (d.core.shape d.H).flatten.length + d.D0 = d.R :=
  Nat.add_sub_of_le d.good_size

theorem menu_pos : 0 < d.menu.length := table_pos ..

theorem used_le : d.used.Le d.t := d.t.core_le d.kept

theorem extra_size : d.extra.size d.H = d.E := by
  rw [extra,d.used_le.difference,used,Task.repeat_size]
  rfl

theorem included (f : Nat → Tint)
    (hit : ((List.range d.n).map f).Perm (d.t.all d.H))
    (p : Nat → Nat) (j : Nat) (good : bad d.q d.R d.D p f j = false) :
    Below (d.core.all d.H) ((column d.q d.R p j).map f) := by
  intro c
  rw [lane_count]
  have l : d.R*d.q ≤ d.n := d.lo
  have u : d.n < d.R*d.q+d.q := d.hi
  have bound : (d.t.all d.H).count c ≤ total d.q d.R f c + (d.n-d.R*d.q) := by
    have e := hit.count_eq c
    conv at e =>
      lhs
      rw [← Nat.add_sub_of_le l,List.range_add,List.map_append,List.count_append,total_count]
    rw [← e]
    apply Nat.add_le_add_left
    apply Nat.le_trans List.count_le_length
    simp only [List.length_map,List.length_range,Nat.le_refl]
  by_cases h : 0 < (d.core.all d.H).count c
  · have z := (d.t.core_count (q:=d.q) (D:=d.D) d.H c).2 h
    change d.q * ((d.core.all d.H).count c + (d.D+1)) ≤ _ at z
    have g := good_lane good c
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at z
    rw [Nat.mul_add] at g
    exact Nat.le_of_mul_le_mul_left (by omega) d.pos
  omega

theorem good_positions (f : Nat → Tint)
    (hit : ((List.range d.n).map f).Perm (d.t.all d.H)) :
    ∃ p cut, (∀ t, t<d.R → p t<d.q) ∧ ∀ j ∈ (front d.q cut).take d.s,
      Below (d.core.all d.H) ((column d.q d.R p j).map f) := by
  obtain ⟨p,hp,le⟩ := few_bad d.q d.R d.D f d.pos
  let cut := bad d.q d.R d.D p f
  have upper := (Nat.le_div_iff_mul_le (Nat.pow_pos (n:=2) d.dev)).mpr
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) le)
  have count : nsum (fun j => (cut j).toNat) d.q ≤ d.q := by
    rw [← filter_range]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  refine ⟨p,cut,hp,fun j hj => d.included f hit p j (front_good d.q d.s cut ?_ j hj)⟩
  unfold cut s at *
  omega

end Deck
end MSSC.Edition2.Rows
