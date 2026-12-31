import Std

/-!
Flow-free rounding for the three parts of a single colour. First allocate
the first part by cumulative integer quotas. Then allocate the second
part on the remaining capacities, leaving the rest to the third part.
The values telescope in each column. Each rounding stage contributes
at most one unit of local discrepancy.
-/
namespace MSSC.Covering

/-- Natural-number form of the absolute error bound on the scaled quantities. -/
def Within (x y tolerance : Nat) : Prop :=
  x ≤ y + tolerance ∧ y ≤ x + tolerance

private def quota (a b s : Nat) : Nat := a * s / (a+b)

private theorem quota_full (a b : Nat) : quota a b (a+b) = a := by
  unfold quota
  by_cases h : 0 < a+b
  · exact Nat.mul_div_cancel _ h
  · have : a = 0 := by omega
    simp [this]

private theorem quota_le (a b s : Nat) : quota a b s ≤ s := by
  unfold quota
  by_cases h : 0 < a+b
  · have m := Nat.div_le_div_right (c := a+b) (Nat.mul_le_mul_right s (Nat.le_add_right a b))
    rwa [Nat.mul_div_cancel_left s h] at m
  · simp [show a + b = 0 by omega]

private def share (a b s x : Nat) := quota a b (s+x) - quota a b s

private theorem share_spec (a b s x : Nat) :
    let u := share a b s x
    u ≤ x ∧ quota a b s + u = quota a b (s+x) ∧
      Within ((a+b)*u) (a*x) (a+b) ∧ Within ((a+b)*(x-u)) (b*x) (a+b) := by
  have mono : quota a b s ≤ quota a b (s+x) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have sum : quota a b s + share a b s x = quota a b (s+x) :=
    Nat.add_sub_of_le mono
  by_cases pos : 0 < a+b
  · have left : (a+b)*quota a b s + (a*s)%(a+b) = a*s := Nat.div_add_mod _ _
    have right : (a+b)*quota a b (s+x) + (a*(s+x))%(a+b) = a*(s+x) :=
      Nat.div_add_mod _ _
    have rem₀ := Nat.mod_lt (a*s) pos
    have rem₁ := Nat.mod_lt (a*(s+x)) pos
    rw [← sum, Nat.mul_add (a+b), Nat.mul_add a] at right
    rw [Nat.mul_add] at rem₁
    have cap := Nat.mul_le_mul_right x (Nat.le_add_right a b)
    have fit : share a b s x ≤ x := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a := a+b)
      rw [Nat.mul_succ]
      omega
    refine ⟨fit,sum,⟨by omega,by omega⟩,?_⟩
    unfold Within
    have extra := Nat.add_mul a b x
    rw [Nat.mul_sub]
    omega
  ·
    simp [share, quota, Within, show a = 0 by omega, show b = 0 by omega]


/-- Errors from the two splits add, since the second target fraction is
at most one. The case of zero residual mass has no division in the proof. -/
private theorem compose {N R x y b v : Nat} (small : b ≤ R) (fits : v ≤ y)
    (first : Within (N*y) (R*x) N) (second : Within (R*v) (b*y) R) :
    Within (N*v) (b*x) (2*N) := by
  by_cases pos : 0 < R
  · have near : Within (R*(N*v)) (b*(N*y)) (R*N) := by
      have left := Nat.mul_le_mul_left N second.1
      have right := Nat.mul_le_mul_left N second.2
      rw [Nat.mul_add] at left right
      simpa only [Within, Nat.mul_left_comm R N v, Nat.mul_left_comm b N y, Nat.mul_comm R N]
        using And.intro left right
    have goal : Within (b*(N*y)) (R*(b*x)) (R*N) := by
      rw [Nat.mul_left_comm R b x]
      exact ⟨Nat.le_trans (Nat.mul_le_mul_left b first.1)
          (by rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right N small) _),
        Nat.le_trans (Nat.mul_le_mul_left b first.2)
          (by rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_right N small) _)⟩
    unfold Within at near goal ⊢
    constructor <;> apply Nat.le_of_mul_le_mul_left _ pos <;>
      rw [Nat.mul_add, Nat.mul_left_comm R 2 N] <;> omega
  · have h := Nat.mul_le_mul_left N fits
    have ab : b = 0 := by omega
    have z : R = 0 := by omega
    simp [z, Within] at first
    simp [ab, Within]
    omega

abbrev ChunkRow := Nat × Nat × Nat

def chunkSize (r : ChunkRow) : Nat := r.1 + r.2.1 + r.2.2

/-- The first part is within one unit. Each later part is within two. -/
def RowBounds (a b c : Nat) (r : ChunkRow) : Prop :=
  let N := a+b+c
  Within (N*r.1) (a*chunkSize r) N ∧
  Within (N*r.2.1) (b*chunkSize r) (2*N) ∧
  Within (N*r.2.2) (c*chunkSize r) (2*N)

private def remaining (a b c s : Nat) := s - quota a (b+c) s

private def makeRow (a b c s x : Nat) : ChunkRow :=
  let u := share a (b+c) s x
  let v := share b c (remaining a b c s) (x-u)
  (u,v,x-u-v)

private theorem row_spec (a b c s x : Nat) :
    let r := makeRow a b c s x
    chunkSize r = x ∧ RowBounds a b c r ∧
      quota a (b+c) s + r.1 = quota a (b+c) (s+x) ∧
      quota b c (remaining a b c s) + r.2.1 = quota b c (remaining a b c (s+x)) := by
  obtain ⟨fit₀,eq₀,near₀,rest⟩ := share_spec a (b+c) s x
  obtain ⟨fit₁,eq₁,near₁,near₂⟩ := share_spec b c (remaining a b c s)
    (x-share a (b+c) s x)
  have size : chunkSize (makeRow a b c s x) = x := by
    simp only [chunkSize,makeRow]
    omega
  refine ⟨size,?_,eq₀,?_⟩
  · unfold RowBounds
    rw [size, Nat.add_assoc a b c]
    exact ⟨near₀,compose (Nat.le_add_right _ _) fit₁ rest near₁,
      compose (Nat.le_add_left _ _) (Nat.sub_le _ _) rest near₂⟩
  · have restEq : remaining a b c s + (x-share a (b+c) s x) = remaining a b c (s+x) := by
      have := quota_le a (b+c) s
      unfold remaining
      omega
    rw [restEq] at eq₁
    exact eq₁


private def roundFrom (a b c : Nat) : Nat → List Nat → List ChunkRow
  | _, [] => []
  | s, x::xs => makeRow a b c s x :: roundFrom a b c (s+x) xs

/-- Deterministic one-pass allocation of the colour counts in consecutive
chunks. The three targets are the column sums over the whole input. -/
def roundChunks (a b c : Nat) (cs : List Nat) : List ChunkRow := roundFrom a b c 0 cs

private theorem telescope (a b c : Nat) (cs : List Nat) (s : Nat) :
    let rs := roundFrom a b c s cs
    rs.map chunkSize = cs ∧ (∀ r ∈ rs, RowBounds a b c r) ∧
    quota a (b+c) s + (rs.map Prod.fst).sum = quota a (b+c) (s+cs.sum) ∧
    quota b c (remaining a b c s) + (rs.map (fun r => r.2.1)).sum =
      quota b c (remaining a b c (s+cs.sum)) := by
  induction cs generalizing s with
  | nil => simp [roundFrom]
  | cons x xs ih =>
    obtain ⟨size,bounds,eq₁,eq₂⟩ := row_spec a b c s x
    obtain ⟨sizes,good,sum₁,sum₂⟩ := ih (s+x)
    simp only [roundFrom, List.map_cons, List.sum_cons, size, sizes]
    refine ⟨trivial,?_,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with h|h
      · exact h.symm ▸ bounds
      · exact good r h
    · rw [← Nat.add_assoc, eq₁, ← Nat.add_assoc s, sum₁]
    · rw [← Nat.add_assoc, eq₂, ← Nat.add_assoc s, sum₂]

private theorem size_sum (rs : List ChunkRow) :
    (rs.map chunkSize).sum =
      (rs.map Prod.fst).sum + (rs.map (fun r => r.2.1)).sum + (rs.map (fun r => r.2.2)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [chunkSize, List.map_cons, List.sum_cons]
    omega

/-- Sizes in input order, exact column margins, and coordinatewise errors. -/
structure ChunkRounding (a b c : Nat) (cs : List Nat) (rs : List ChunkRow) : Prop where
  length : rs.length = cs.length
  sizes : rs.map chunkSize = cs
  first : (rs.map Prod.fst).sum = a
  second : (rs.map (fun r => r.2.1)).sum = b
  third : (rs.map (fun r => r.2.2)).sum = c
  bounds : ∀ r ∈ rs, RowBounds a b c r

theorem roundChunks_spec (a b c : Nat) (cs : List Nat) (h : cs.sum = a+b+c) :
    ChunkRounding a b c cs (roundChunks a b c cs) := by
  obtain ⟨sizes,bounds,sum₁,sum₂⟩ := telescope a b c cs 0
  have whole : quota a (b+c) cs.sum = a := by rw [h, Nat.add_assoc, quota_full]
  have rem : remaining a b c cs.sum = b+c := by
    unfold remaining
    rw [whole,h]
    omega
  have start (u v : Nat) : quota u v 0 = 0 := by simp [quota]
  have startR : remaining a b c 0 = 0 := by simp [remaining]
  simp only [startR, start, Nat.zero_add, whole, rem, quota_full] at sum₁ sum₂
  refine ⟨?_,sizes,sum₁,sum₂,?_,bounds⟩
  · simpa only [roundChunks, List.length_map] using congrArg List.length sizes
  · have total := size_sum (roundFrom a b c 0 cs)
    rw [sizes, h, sum₁, sum₂] at total
    unfold roundChunks
    omega

#guard roundChunks 0 0 0 [0,0] == [(0,0,0),(0,0,0)]
#guard roundChunks 0 0 0 [] == []
#guard roundChunks 4 0 0 [1,0,3] == [(1,0,0),(0,0,0),(3,0,0)]
#guard roundChunks 2 3 4 [3,2,4] == [(0,1,2),(1,0,1),(1,2,1)]

end MSSC.Covering
