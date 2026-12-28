import SerialTag32.EcoSweep

/-! The three flags at CHECK measure disorder, available space and
the position of the live suffix relative to the marked suffix. -/
namespace SerialTag32
namespace Eco
open Sorting

theorem clean2 {α : Type} (x y : Option α) (zs : List (Option α)) :
    depth (x::y::zs) = 0 ↔ (x.isSome && y.isNone) = false ∧ depth (y::zs) = 0 := by
  cases x with
  | none => simp [depth]
  | some x =>
    cases y with
    | none => simp [depth,holes]
    | some y => by_cases h : holes zs = 0 <;> simp [depth,holes,h]

theorem fuel_pair (x y : Row) (ys : Rows) :
    fuel (x::y::ys) = 0 ↔ dirty x y = false ∧ fuel (y::ys) = 0 := by
  have a := clean2 x.1 y.1 (codes ys)
  have b := clean2 (mark x) (mark y) (marks ys)
  have c : ((mark x).isSome && (mark y).isNone) = (x.2 && !y.2) := by
    simp [mark];cases x.2 <;> cases y.2 <;> rfl
  rw [c] at b
  change max (depth (x.1 :: y.1 :: codes ys)) (depth (mark x :: mark y :: marks ys)) = 0 ↔
    (swap x y || (x.2 && !y.2)) = false ∧
    max (depth (y.1::codes ys)) (depth (mark y :: marks ys)) = 0
  simp only [Bool.or_eq_false_iff,swap]
  simp only [Nat.max_eq_zero_iff, a, b, and_assoc, and_left_comm, and_comm]

theorem stable (x y : Row) (e : dirty x y = false) : high x y = y := by
  obtain ⟨s,h⟩ := Bool.or_eq_false_iff.mp e
  unfold high
  rw [s]
  obtain ⟨a,f⟩ := x
  obtain ⟨b,g⟩ := y
  cases f <;> cases g <;> first | rfl | contradiction

def vacancy : Rows → Bool
  | [] => false
  | x::xs => x.1.isNone || vacancy xs

def unmarked : Rows → Bool
  | [] => false
  | x::xs => (x.1.isSome && !x.2) || unmarked xs

theorem stats (a : Stats) (x : Row) (xs : Rows) :
    ((tally a x xs).1 = false ↔ a.1 = false ∧ fuel (x::xs) = 0) ∧
    (tally a x xs).2.1 = (a.2.1 || vacancy xs) ∧
    (tally a x xs).2.2 = (a.2.2 || unmarked xs) := by
  induction xs generalizing a x with
  | nil =>
    have d {α : Type} (x : Option α) : depth [x] = 0 := by cases x <;> rfl
    have e : fuel [x] = 0 := by simp [fuel,marks,codes,d]
    simp [tally,e,vacancy,unmarked]
  | cons y ys ih =>
    obtain ⟨d,b,c⟩ := ih (note a x y) (high x y)
    rw [tally]
    refine ⟨?_,by rw [b];simp [note,vacancy,Bool.or_assoc],
      by rw [c];simp [note,unmarked,Bool.or_assoc]⟩
    rw [d,fuel_pair]
    by_cases h : dirty x y = false
    · simp [stable x y h,note,h]
    · simp [note,h]

theorem check_flags (x : Row) (xs : Rows) :
    ((flagsOf x xs).1 = false ↔ fuel (x::xs) = 0) ∧
    (flagsOf x xs).2.1 = vacancy (x::xs) ∧
    (flagsOf x xs).2.2 = unmarked (x::xs) := by
  simpa only [flagsOf,status,vacancy,unmarked,true_and] using stats (status x) x xs

theorem vacancy_iff (xs : Rows) : vacancy xs = false ↔ (load xs).length = xs.length := by
  have a := count (codes xs)
  change holes (codes xs) + (load xs).length = _ at a
  rw [codes,List.length_map] at a
  have b : vacancy xs = false ↔ holes (codes xs) = 0 := by
    clear a
    induction xs with
    | nil => simp [vacancy,codes,holes]
    | cons x xs ih =>
      obtain ⟨c,m⟩ := x
      cases c <;> simp [vacancy,codes,holes] at ih ⊢ <;> exact ih
  rw [b];unfold codes;omega

theorem unmarked_iff (xs : Rows) (e : fuel xs = 0) :
    unmarked xs = false ↔ (load xs).length ≤ weight xs := by
  induction xs with
  | nil => simp [unmarked,load,weight,codes,marks,contents]
  | cons x xs ih =>
    have c : depth (x.1::codes xs) = 0 ∧ depth (mark x::marks xs) = 0 := by
      change max (depth (x.1::codes xs)) (depth (mark x::marks xs)) = 0 at e
      omega
    have tail {α : Type} (a : Option α) (v : List (Option α)) (h : depth (a::v) = 0) :
        depth v = 0 ∧ (a.isSome = true → holes v = 0) := by
      cases a with
      | none => exact ⟨h,by simp⟩
      | some a =>
        have hz : holes v = 0 := by rw [depth] at h;split at h <;> omega
        exact ⟨solid v hz,fun _ => hz⟩
    obtain ⟨x1,x2⟩ := tail _ _ c.1
    obtain ⟨y1,y2⟩ := tail _ _ c.2
    have a := count (codes xs)
    have b := count (marks xs)
    rw [show (codes xs).length = xs.length by simp [codes]] at a
    rw [show (marks xs).length = xs.length by simp [marks]] at b
    have z := ih (by unfold fuel;rw [x1,y1];rfl)
    change unmarked xs = false ↔ (contents (codes xs)).length ≤ (contents (marks xs)).length at z
    change ((x.1.isSome && !x.2) || unmarked xs) = false ↔
      (contents (x.1::codes xs)).length ≤ (contents (mark x::marks xs)).length
    obtain ⟨k,m⟩ := x
    cases k <;> cases m <;> simp [mark,contents,z] at x2 y2 ⊢ <;> omega

theorem unchanged (x : Row) (xs : Rows) (e : fuel (x::xs) = 0) : bubble x xs = x::xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨d,r⟩ := (fuel_pair _ _ _).mp e
    have f : low x y = x := by
      obtain ⟨s,h⟩ := Bool.or_eq_false_iff.mp d
      unfold low
      rw [s]
      obtain ⟨a,m⟩ := x
      obtain ⟨b,n⟩ := y
      cases m <;> cases n <;> first | rfl | contradiction
    rw [bubble,f,stable x y d,ih y r]

end Eco
end SerialTag32
