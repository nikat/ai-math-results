import Std

/-!
# Nonnegative combinations of integer vectors

A column is indexed by any type with an explicit exhaustive list.
The coefficients are read low bit first. Subtracting one subset sum
and halving the residual gives a finite set of possible carries.
-/
namespace ClockSpectra.Linear
abbrev V (ι : Type) := ι → Int
variable {ι : Type}
def nilV : V ι := fun _ => 0
def plus (x y : V ι) : V ι := fun i => x i + y i
def sub (x y : V ι) : V ι := fun i => x i - y i
def scale (n : Nat) (x : V ι) : V ι := fun i => n*x i
@[simp] theorem plus_zero (v : V ι) : plus v nilV = v := by funext i;simp [plus,nilV]
@[simp] theorem zero_plus (v : V ι) : plus nilV v = v := by funext i;simp [plus,nilV]
theorem plus_assoc (x y z : V ι) : plus (plus x y) z = plus x (plus y z) := by
  funext i;simp [plus,Int.add_assoc]
theorem plus_comm (x y : V ι) : plus x y = plus y x := by funext i;simp [plus,Int.add_comm]

def Comb (b : Nat) : List (V ι) → V ι → Prop
  | [], v => v = nilV
  | x::xs, v => ∃ n ≤ b, ∃ w, Comb b xs w ∧ v = plus (scale n x) w
def Span (xs : List (V ι)) (v : V ι) := ∃ b, Comb b xs v
variable {b c : Nat} {xs ys : List (V ι)} {v w x : V ι}

theorem Comb.mono (h : Comb b xs v) (le : b ≤ c) : Comb c xs v := by
  induction xs generalizing v with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨n,hn,y,hy,rfl⟩ := h
    exact ⟨n,Nat.le_trans hn le,y,ih hy,rfl⟩

@[simp] theorem span_nil : Span [] v ↔ v = nilV :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

theorem span_cons : Span (x::xs) v ↔ ∃ n w, Span xs w ∧ v = plus (scale n x) w := by
  constructor
  · rintro ⟨b,n,_,w,h,rfl⟩
    exact ⟨n,w,⟨b,h⟩,rfl⟩
  · rintro ⟨n,w,⟨b,h⟩,rfl⟩
    exact ⟨n+b,n,by omega,w,h.mono (by omega),rfl⟩

theorem span_zero (xs : List (V ι)) : Span xs nilV := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact span_cons.mpr ⟨0,_,ih,by funext i; simp [plus,scale,nilV]⟩

theorem Span.add (h : Span xs v) (g : Span xs w) : Span xs (plus v w) := by
  induction xs generalizing v w with
  | nil => simp_all
  | cons x xs ih =>
    obtain ⟨n,u,hu,rfl⟩ := span_cons.mp h
    obtain ⟨m,t,ht,rfl⟩ := span_cons.mp g
    exact span_cons.mpr ⟨n+m,_,ih hu ht,by funext i; simp [plus,scale,Int.add_mul];omega⟩

theorem Span.scale (h : Span xs v) (n : Nat) : Span xs (Linear.scale n v) := by
  induction n with
  | zero =>
    rw [show Linear.scale 0 v = nilV by funext i; simp [Linear.scale,nilV]]
    exact span_zero _
  | succ n ih =>
    rw [show Linear.scale (n+1) v = plus (Linear.scale n v) v by
      funext i;simp [Linear.scale,plus,Int.add_mul]]
    exact ih.add h

theorem span_append : Span (xs++ys) v ↔ ∃ u w, Span xs u ∧ Span ys w ∧ v = plus u w := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append,span_cons]
    constructor
    · rintro ⟨n,t,ht,rfl⟩
      obtain ⟨u,w,hu,hw,rfl⟩ := ih.mp ht
      exact ⟨_,w,span_cons.mpr ⟨n,u,hu,rfl⟩,hw,(plus_assoc ..).symm⟩
    · rintro ⟨z,w,hz,hw,rfl⟩
      obtain ⟨n,u,hu,rfl⟩ := span_cons.mp hz
      exact ⟨n,_,ih.mpr ⟨_,_,hu,hw,rfl⟩,plus_assoc ..⟩

def digits : List (V ι) → List (V ι)
  | [] => [nilV]
  | x::xs => digits xs ++ (digits xs).map (plus x)

def equation (v d w : V ι) : Prop := ∀ i, v i = d i + 2*w i
def half (v d : V ι) : V ι := fun i => (v i - d i)/2

theorem Comb.split (h : Comb b xs v) :
    ∃ d ∈ digits xs, ∃ w, equation v d w ∧ Comb (b/2) xs w := by
  induction xs generalizing v with
  | nil =>
    rw [Comb] at h
    subst v
    exact ⟨nilV,by simp [digits],nilV,by simp [equation,nilV],rfl⟩
  | cons x xs ih =>
    obtain ⟨n,hn,z,hz,rfl⟩ := h
    obtain ⟨d,hd,w,he,hw⟩ := ih hz
    have a : Comb (b/2) (x::xs) (plus (scale (n/2) x) w) :=
      ⟨n/2,by omega,_,hw,rfl⟩
    by_cases hh : n%2 = 0
    · refine ⟨d,List.mem_append_left _ hd,_,?_,a⟩
      intro i
      have en : (n : Int) = 2*((n/2:Nat):Int) := by omega
      simp only [plus,scale,en,Int.mul_assoc]
      specialize he i
      omega
    · refine ⟨plus x d,List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩),_,?_,a⟩
      intro i
      have en : (n : Int) = 2*((n/2:Nat):Int)+1 := by omega
      simp only [plus,scale,en,Int.add_mul,Int.one_mul,Int.mul_assoc]
      specialize he i
      omega

theorem Comb.zero (h : Comb 0 xs v) : v = nilV := by
  induction xs generalizing v with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨n,hn,z,hz,rfl⟩ := h
    rw [ih hz,plus_zero]
    funext i
    simp [scale,show n=0 by omega,nilV]

theorem equation.combine {d : V ι} (he : equation v d w)
    (hd : d ∈ digits xs) (hw : Span xs w) : Span xs v := by
  have h : Span xs d := by
    clear he
    induction xs generalizing d w with
    | nil => simpa [digits] using hd
    | cons x xs ih =>
      obtain ⟨_,u,hu,_⟩ := span_cons.mp hw
      rcases List.mem_append.mp hd with h|h
      · exact span_cons.mpr ⟨0,_,ih h hu,by funext i;simp [plus,scale]⟩
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact span_cons.mpr ⟨1,_,ih ht hu,by funext i;simp [plus,scale]⟩
  have e : v = plus d (scale 2 w) := by funext i;simpa [plus,scale] using he i
  rw [e]
  exact h.add (hw.scale 2)
end ClockSpectra.Linear
