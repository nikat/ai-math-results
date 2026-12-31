import MSSC.PackCluster

namespace MSSC.Pack.Cluster
variable {w i j l m r : Nat}

def count (w : Nat) := 2*w-1
def height (w : Nat) := (budget w+1)*(count w*count w)+budget w
def point (w r : Nat) (q : Int) := (q^(budget w+1))^r

def left (w i r : Nat) (q : Int) := A w i q (point w r q)
def right (w l j r : Nat) (q : Int) := B w l j q (point w r q)
def out (w l m r : Nat) (q : Int) :=
  q^pad w l m * sample (count w) r (q^(budget w+1)) (node w l m q)

theorem sample_lead (hi : i < w) (hl : l < w) (hj : j < w) (hm : m < w) :
    Leading (height w) (if i=l ∧ j=m then 1 else 0) (fun q =>
      accum (List.range (2*w)) (fun r => left w i r q * right w l j r q * out w l m r q)) := by
  apply (pair_lead w i l j m hl hm).nest (count w * count w)
  intro q pos
  let f := fun x => A w i q x * B w l j q x * q^pad w l m
  have df := ((A_degree hi q).mul (B_degree l hj q)).mul (Degree.const 0 (q^pad w l m))
  have le : (w-1)+(w-1)+0 < count w := by unfold count; omega
  obtain ⟨e,he⟩ := sample_poly (q^(budget w+1)) (node w l m q) (Int.pow_pos pos) (f:=f) df le
  rw [show count w+1 = 2*w by unfold count; omega] at he
  exact ⟨e,by simpa only [left,right,out,point,f,Int.mul_assoc] using he⟩

def bound (w : Nat) := (budget w+1)*(2*w)+gap w+2*w
def deg (w : Nat) := w*bound w + 2*(w*w)+(budget w+1)*(2*(count w*count w))+count w*bound w

theorem node_deg (hl : l < w) (hm : m < w) : Degree (bound w) (node w l m) := by
  apply Degree.add
  · exact Degree.pure _ (by unfold bound; omega)
  · exact ((Degree.pure _ (Nat.le_refl (gap w))).mul (Degree.pure _ (Nat.le_refl m))).mono
      (by unfold bound; omega)

theorem point_deg (hr : r < 2*w) : Degree (bound w) (point w r) := by
  change Degree (bound w) (fun q => (q^(budget w+1))^r)
  simp only [← Int.pow_mul]
  apply Degree.pure
  have := Nat.mul_le_mul_left (budget w+1) (Nat.le_of_lt hr)
  unfold bound
  omega

theorem left_deg (i : Nat) (hr : r < 2*w) : Degree (deg w) (left w i r) := by
  have h := Degree.times (d:=bound w) (List.range w)
    (fun k q => sep i k q (point w r q)) (by
      intro k hk
      have a : Degree (bound w) (fun q => q^k) :=
        Degree.pure _ (by have := List.mem_range.mp hk; unfold bound; omega)
      by_cases e : i=k
      · simp only [sep,ite_eq_left e]; exact Degree.const _ _
      simp only [sep,ite_eq_right e]
      by_cases u : i < k
      · simp only [ite_eq_left u]; exact (point_deg hr).sub a
      · simp only [ite_eq_right u]; exact a.sub (point_deg hr))
  rw [List.length_range] at h
  exact h.mono (by unfold deg; omega)

theorem right_deg (hl : l < w) (j : Nat) (hr : r < 2*w) : Degree (deg w) (right w l j r) := by
  have h := Degree.times (d:=bound w) (List.range w)
    (fun k q => shifted w l j k q (point w r q)) (by
      intro k hk
      have a := node_deg hl (List.mem_range.mp hk)
      by_cases e : j=k
      · simp only [shifted,ite_eq_left e]; exact Degree.pure _ (by unfold bound; omega)
      simp only [shifted,ite_eq_right e]
      by_cases u : j < k
      · simp only [ite_eq_left u]; exact (point_deg hr).sub a
      · simp only [ite_eq_right u]; exact a.sub (point_deg hr))
  rw [List.length_range] at h
  exact h.mono (by unfold deg; omega)

theorem out_deg (hl : l < w) (hm : m < w) (r : Nat) : Degree (deg w) (out w l m r) := by
  exact ((Degree.pure _ (Nat.le_refl (pad w l m))).mul
    (sample_degree (node_deg hl hm) (count w) r (budget w+1))).mono (by unfold deg pad; omega)

end MSSC.Pack.Cluster
