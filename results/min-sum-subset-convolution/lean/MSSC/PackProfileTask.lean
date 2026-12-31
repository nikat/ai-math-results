import MSSC.PackTypeMass

/-! Actual task types are obtained from the same rounded integer
fields as the matrix program. No list is supplied in the input. -/
namespace MSSC.Edition2.Profile
open Rows

def region (D : Design) (N i l j : Nat) :=
  form (zoneI D N i l j) (zoneJ D N i l j) (zoneL D N i l j)

def ordinary (D : Design) (i l j : Nat) :=
  form (roundedCount D Point.x i l j) (roundedCount D Point.y i l j)
    (roundedCount D Point.z i l j)

def frozen (D : Design) (i l j : Nat) := form (roundedCount D Point.eta i l j) 0 0

def localPrefix (D : Design) (N : Nat) :=
  form (N*(recipe D).z1) (N*(recipe D).z2) (N*(recipe D).z3)

def localSuffix (D : Design) (N : Nat) :=
  form (N*(recipe D).x1) (N*(recipe D).x2) 0

def letterType (D : Design) (N : Nat) :=
  form (N*((recipe D).z1+(recipe D).x1)) (N*((recipe D).z2+(recipe D).x2))
    (N*(recipe D).z3)

def job (D : Design) (N i l j : Nat) : Task :=
  ⟨region D N i l j,ordinary D i l j,frozen D i l j,copies D N i l j⟩

theorem letter_pos (D : Design) (hd : D ∈ designs) (N : Nat) (pos : 0 < N) :
    0 < (letterType D N).length := by
  have hz : 0 < (recipe D).z3 := by
    simp only [designs,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [letterType,form_length]
  have := Nat.mul_pos pos hz
  omega

theorem letter_split (D : Design) (N : Nat) :
    (letterType D N).Perm (localPrefix D N ++ localSuffix D N) := by
  apply List.Perm.symm
  unfold letterType
  apply form_perm <;> simp only [localPrefix,localSuffix,List.count_append,form_zero,form_one,
    form_two,Nat.add_zero,Nat.mul_add]

theorem assembled {a b c x y z f t m n p i j l : Nat}
    (u : a+x+t*m+f = i) (v : b+y+t*n = j) (w : c+z+t*p = l) :
    ((Task.mk (form a b c) (form x y z) (form f 0 0) t).all (form m n p)).Perm
      (form i j l) := by
  apply form_perm <;> rw [Task.counts] <;> simp only [form_zero,form_one,form_two] <;> omega

theorem job_typed (D : Design) (N i l j : Nat)
    (a : zoneI D N i l j + roundedCount D Point.x i l j +
      copies D N i l j * (N*((recipe D).z1+(recipe D).x1)) + roundedCount D Point.eta i l j = i)
    (b : zoneJ D N i l j + roundedCount D Point.y i l j +
      copies D N i l j * (N*((recipe D).z2+(recipe D).x2)) = j)
    (c : zoneL D N i l j + roundedCount D Point.z i l j +
      copies D N i l j * (N*(recipe D).z3) = l) :
    ((job D N i l j).all (letterType D N)).Perm (form i j l) := by
  exact assembled a b c

variable {I : Type} {S : Scope I} {i l j : I → Nat}

theorem job_readable (D : Design) (N : Nat)
    (x : Reads S i) (y : Reads S l) (z : Reads S j)
    (size : Poly S.n (fun a => i a+l a+j a))
    (len : ∀ a, (job D N (i a) (l a) (j a)).size (letterType D N) = i a + l a + j a) :
    TaskRead S (fun a => job D N (i a) (l a) (j a)) := by
  obtain ⟨X,Y,Z,_,_,E⟩ := coordinates
  obtain ⟨u,v,w,_,_,b,_⟩ := fields D N x y z
  have cap (a : I) := Nat.le_of_eq (len a)
  have part (a : I) :
      (job D N (i a) (l a) (j a)).g.length ≤ i a+l a+j a ∧
      (job D N (i a) (l a) (j a)).y.length ≤ i a+l a+j a ∧
      (job D N (i a) (l a) (j a)).z.length ≤ i a+l a+j a := by
    have bound {x y z b n : Nat} (le : x+y+z+b ≤ n) : x≤n ∧ y≤n ∧ z≤n := by omega
    have h := cap a
    rw [Task.sizes] at h
    exact bound h
  simp only [job,region,ordinary,frozen,form_length] at part
  exact ⟨form_readable u v w (size.le fun a => (part a).1),
    form_readable (rounded D X x y z) (rounded D Y x y z) (rounded D Z x y z)
      (size.le fun a => (part a).2.1),
    form_readable (rounded D E x y z) (.const _ 0) (.const _ 0) (size.le fun a => (part a).2.2),
    b,size.le (fun _ => Nat.min_le_left ..)⟩

end MSSC.Edition2.Profile
