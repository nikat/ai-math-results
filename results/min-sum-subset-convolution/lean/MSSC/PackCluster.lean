import MSSC.PackSampling

/-! Interpolate in clusters of w points around the centres q^l.
The shifted differences use the same signs as ordinary interpolation. -/
namespace MSSC.Pack
variable {w i j d : Nat}

theorem Degree.times_omit (xs : List Nat) (hi : i ∈ xs)
    (f : Nat → Int → Int) (h : ∀ k, Degree 1 (f k)) (hz : Degree 0 (f i)) :
    Degree (xs.length-1) (fun q => Pack.times xs (fun k => f k q)) := by
  induction xs with
  | nil => simp at hi
  | cons k xs ih =>
    rw [List.length_cons,Nat.add_sub_cancel]
    rcases List.mem_cons.mp hi with e | mem
    · subst k
      have p := hz.mul (Degree.times xs f (fun l _ => h l))
      simpa only [Nat.mul_one,Nat.zero_add,times_cons] using p
    · have p := (h k).mul (ih mem)
      have : xs.length ≠ 0 := Nat.ne_of_gt (List.length_pos_of_mem mem)
      rw [show 1+(xs.length-1)=xs.length by omega] at p
      exact p

namespace Cluster

def gap (w : Nat) := 2*(w*w)+1
def budget (w : Nat) := w*gap w+2*(w*w)
def pad (w i j : Nat) := 2*(w*w) - (weight w i + weight w j)

def node (w l j : Nat) (q : Int) := q^l + q^gap w*q^j

def A (w i : Nat) (q x : Int) := times (List.range w) (fun k => sep i k q x)

def shifted (w l j k : Nat) (q x : Int) :=
  if j = k then q^gap w else
    if j < k then x - node w l k q else node w l k q - x

def B (w l j : Nat) (q x : Int) :=
  times (List.range w) (fun k => shifted w l j k q x)

theorem A_degree (hi : i < w) (q : Int) : Degree (w-1) (A w i q) := by
  have h := Degree.times_omit (List.range w) (List.mem_range.mpr hi)
    (fun k x => sep i k q x) (by
      intro k
      by_cases e : i = k
      · simp only [sep,ite_eq_left e]; exact Degree.const _ _
      simp only [sep,ite_eq_right e]
      by_cases l : i < k
      · simp only [ite_eq_left l]; exact Degree.line.sub (Degree.const _ _)
      · simp only [ite_eq_right l]; exact (Degree.const _ _).sub Degree.line)
    (by simp only [sep,ite_true]; exact Degree.const _ _)
  rw [List.length_range] at h
  exact h

theorem B_degree (l : Nat) (hj : j < w) (q : Int) : Degree (w-1) (B w l j q) := by
  have h := Degree.times_omit (List.range w) (List.mem_range.mpr hj)
    (fun k x => shifted w l j k q x) (by
      intro k
      by_cases e : j = k
      · simp only [shifted,ite_eq_left e]; exact Degree.const _ _
      simp only [shifted,ite_eq_right e]
      by_cases u : j < k
      · simp only [ite_eq_left u]; exact Degree.line.sub (Degree.const _ _)
      · simp only [ite_eq_right u]; exact (Degree.const _ _).sub Degree.line)
    (by simp only [shifted,ite_true]; exact Degree.const _ _)
  rw [List.length_range] at h
  exact h

theorem B_zero (l m : Nat) (hm : m < w) (ne : m ≠ j) (q : Int) :
    B w l j q (node w l m q) = 0 := by
  exact times_zero _ _ m (List.mem_range.mpr hm) (by simp [shifted,Ne.symm ne])

theorem A_lead (w i : Nat) : Leading (weight w i) 1 (fun q => A w i q (q^i)) :=
  Leading.times (List.range w) (ord i) (fun k q => sep i k q (q^i)) (fun k _ => sep_lead i k)

theorem B_value (w l j : Nat) (q : Int) :
    B w l j q (node w l j q) = q^(w*gap w) * A w j q (q^j) := by
  have h : ∀ xs : List Nat, times xs (fun k => shifted w l j k q (node w l j q)) =
      q^(xs.length*gap w) * times xs (fun k => sep j k q (q^j)) := by
    intro xs
    induction xs with
    | nil => simp [times]
    | cons k xs ih =>
      have e : shifted w l j k q (node w l j q) = q^gap w * sep j k q (q^j) := by
        unfold shifted node sep
        by_cases r : j = k <;> by_cases s : j < k <;> simp [r,s] <;> grind
      rw [times_cons,times_cons,e,ih,List.length_cons,Nat.succ_mul,Int.pow_add]
      ac_rfl
  simpa only [B,A,List.length_range] using h (List.range w)

theorem B_lead (w l j : Nat) : Leading (w*gap w+weight w j) 1
    (fun q => B w l j q (node w l j q)) := by
  have h := (Leading.mono (w*gap w) 1).mul (A_lead w j)
  simpa only [Int.one_mul,B_value] using h

theorem A_cluster (w i l m : Nat) (hl : l < w) :
    Leading (weight w l) (if i=l then 1 else 0)
      (fun q => A w i q (node w l m q)) := by
  intro q hq
  have h : ∀ xs : List Nat, ∃ e, times xs (fun k => sep i k q (node w l m q)) =
      times xs (fun k => sep i k q (q^l)) + q^gap w*e := by
    intro xs
    induction xs with
    | nil => exact ⟨0,by simp [times]⟩
    | cons k xs ih =>
      obtain ⟨u,hu⟩ := ih
      have e : ∃ v, sep i k q (node w l m q) = sep i k q (q^l) + q^gap w*v := by
        by_cases a : i = k
        · exact ⟨0,by simp [sep,a]⟩
        by_cases b : i < k
        · exact ⟨q^m,by simp [sep,node,a,b]; grind⟩
        · exact ⟨-(q^m),by simp [sep,node,a,b]; grind⟩
      obtain ⟨v,hv⟩ := e
      refine ⟨sep i k q (q^l)*u + v*times xs (fun j => sep i j q (q^l)) + q^gap w*v*u,?_⟩
      rw [times_cons,times_cons,hv,hu]
      grind
  obtain ⟨u,hu⟩ := h (List.range w)
  have g : ∃ e, A w i q (q^l) = q^weight w l*((if i=l then 1 else 0)+q*e) := by
    by_cases e : i=l
    · subst l
      rw [ite_eq_left rfl]
      exact A_lead w i q hq
    · unfold A
      rw [times_zero _ _ l (List.mem_range.mpr hl) (by simp [sep,e])]
      exact ⟨0,by simp [e]⟩
  obtain ⟨v,hv⟩ := g
  change A w i q (node w l m q) = A w i q (q^l) + _ at hu
  let r := gap w - (weight w l+1)
  have er : gap w = weight w l+1+r := by
    have := weight_bound w l
    unfold r gap
    omega
  refine ⟨v+q^r*u,?_⟩
  dsimp only
  rw [hu,hv,er,Int.pow_add,Int.pow_succ]
  grind

theorem pair_lead (w i l j m : Nat) (hl : l < w) (hm : m < w) :
    Leading (budget w) (if i=l ∧ j=m then 1 else 0)
      (fun q => A w i q (node w l m q) * B w l j q (node w l m q) * q^(pad w l m)) := by
  by_cases e : j=m
  · subst j
    have h := ((A_cluster w i l m hl).mul (B_lead w l m)).mul (Leading.mono (pad w l m) 1)
    have order : weight w l + (w*gap w+weight w m) + pad w l m = budget w := by
      have := weight_bound w l
      have := weight_bound w m
      unfold budget pad
      omega
    simpa only [order,Int.one_mul,Int.mul_one,and_true] using h
  · intro q _
    exact ⟨0,by simp [B_zero l m hm (Ne.symm e),e]⟩

end Cluster
end MSSC.Pack
