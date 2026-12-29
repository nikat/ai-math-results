import DualColoring.BoundedHeap
import DualColoring.UniformDecision

/-!
# Input image and transfer of one-sided correctness

The initial memory image has a six-cell header, the row-major adjacency
matrix, and the tape. Each input entry occupies one numeric cell. No
auxiliary field tables, graph summaries or schedules occur in this image.

The counting experiment supplies only valid tapes. The interface rejects
malformed lists so the no-instance statement still quantifies over every
list of naturals.
-/
namespace DualColoring.Uniform.Bounded
open Machine (Val Enc put)
open Detection

namespace Heap
variable {w n k : Nat}

/-- The root points to the two pairs at 2 and 4. -/
private def header (n k la lx : Nat) : Nat → Handle w
  | 0 => .pair (wrap w 2)
  | 1 => .pair (wrap w 4)
  | 2 => .num (wrap w n)
  | 3 => .num (wrap w k)
  | 4 => .vec (wrap w 6) (wrap w la)
  | _ => .vec (wrap w (6+la)) (wrap w lx)

private def cell (n k : Nat) (a : Array Bool) (xs : Vec) (i : Nat) :
    Option (Handle w) :=
  if i < 6 then some (header n k a.size xs.size i)
  else if i < 6+a.size then some (.num (wrap w (a[i-6]?.getD false).toNat))
  else if i < 6+a.size+xs.size then some (.num (wrap w (xs[i-(6+a.size)]?.getD 0)))
  else none

/-- Input as a word-addressed image. The first free address is immediately
after the tape. Reading one cell uses at most one input array access. -/
def input (w n k : Nat) (a : Array Bool) (xs : Vec) : Store w × Handle w :=
  (⟨wrap w (6+a.size+xs.size),fun p => cell n k a xs p.val⟩, .pair (wrap w 0))

theorem input_size (n : Nat) : 6+n*n+n*n ≤ (n+2)^20 := by
  have h : 2 * (n+2)^2 ≤ (n+2)^20 := by
    rw [show 20 = 18+2 by rfl, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 2^18)
      (Nat.pow_le_pow_left (by omega) _))
  refine Nat.le_trans ?_ h
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add n n 2]
  omega

theorem input_scalar_bound (n : Nat) : (128*(n+1))^2 ≤ (n+2)^20 := by
  rw [Nat.mul_pow, show 20 = 18+2 by rfl, Nat.pow_add]
  exact Nat.mul_le_mul
    (Nat.le_trans (by decide : 128^2 ≤ 2^18) (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (by omega) _)

private theorem rep_num {S : Store w} {u : Word w} {v : Nat} (h : u.val = v) :
    Rep S (.num u) (.num v) := h ▸ Rep.num u

private theorem arr {S : Store w} {p : Nat} {α : Type} [Enc α]
    (a : Array α) (f : α → Nat) (hf : ∀ x, put x = .num (f x))
    (lim : ∀ x ∈ a, f x < 2^w) (bound : p + a.size ≤ S.top.val)
    (mem : ∀ (i : Nat) (hi : i < a.size),
      S.mem (wrap w (p+i)) = some (.num (wrap w (f a[i])))) :
    Rep S (.vec (wrap w p) (wrap w a.size)) (put a) := by
  change Rep S _ (.vec (a.toList.map put))
  have hp : (wrap w p).val = p := wrap_val (by omega)
  refine .vec (by rw [List.length_map,Array.length_toList,wrap_val (by omega)])
    (by rw [hp,wrap_val (by omega)]; exact bound) ?_ ?_
  · intro i hi
    rw [List.length_map,Array.length_toList] at hi
    rw [hp,mem i hi]
    simp
  · intro i hi
    have hi' : i < a.size := by simpa only [List.length_map,Array.length_toList] using hi
    rw [hp,read_some (mem i hi'),List.getElem_map,Array.getElem_toList hi',hf]
    have e := wrap_val (lim _ (Array.getElem_mem hi'))
    exact rep_num e

theorem input_spec {a : Array Bool} {xs : Vec}
    (hk : k ≤ n) (ha : a.size = n*n) (hs : xs.size = n*n)
    (hx : ∀ x ∈ xs, x ≤ (128*(n+1))^2) (room : (n+2)^20 < 2^w) :
    Fresh (input w n k a xs).1 ∧ (input w n k a xs).1.top.val ≤ (n+2)^20 ∧
    Rep (input w n k a xs).1 (input w n k a xs).2 (put ((n,k),(a,xs))) := by
  let S := (input w n k a xs).1
  have total : 6+a.size+xs.size ≤ (n+2)^20 := by rw [ha,hs]; exact input_size _
  have ht : S.top.val = 6+a.size+xs.size := wrap_val (Nat.lt_of_le_of_lt total room)
  have hh (i : Nat) (h : i < 6) :
      S.mem (wrap w i) = some (header n k a.size xs.size i) := by
    change cell n k a xs (wrap w i).val = _
    rw [wrap_val (by omega),cell,if_pos h]
  have hn : n < 2^w := by
    by_cases hn : n = 0
    · omega
    have := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn)
    omega
  refine ⟨?_,ht ▸ total,?_⟩
  · intro i hi
    change S.top.val ≤ i.val at hi
    change cell n k a xs i.val = none
    rw [cell,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have left : Rep S (.pair (wrap w 2)) (put (n,k)) := by
    refine .pair (by rw [wrap_val (by omega)]; omega) (hh 2 (by decide))
      (by rw [wrap_val (by omega)]; exact hh 3 (by decide)) ?_ ?_
    · have e := wrap_val hn
      exact rep_num e
    · have e := wrap_val (Nat.lt_of_le_of_lt hk hn)
      exact rep_num e
  have ra : Rep S (.vec (wrap w 6) (wrap w a.size)) (put a) := by
    refine arr a Bool.toNat (fun _ => rfl) ?_ (by omega) ?_
    · intro x _
      cases x
      · change 0 < 2^w
        omega
      · change 1 < 2^w
        omega
    · intro i hi
      change cell n k a xs (wrap w (6+i)).val = _
      rw [wrap_val (by omega),cell,if_neg (by omega),if_pos (by omega),
        Nat.add_sub_cancel_left,Array.getElem?_eq_getElem hi]
      rfl
  have rx : Rep S (.vec (wrap w (6+a.size)) (wrap w xs.size)) (put xs) := by
    refine arr xs id (fun _ => rfl) ?_ (by omega) ?_
    · intro x h
      exact Nat.lt_of_le_of_lt (Nat.le_trans (hx x h) (input_scalar_bound n)) room
    · intro i hi
      change cell n k a xs (wrap w (6+a.size+i)).val = _
      rw [wrap_val (by omega),cell,if_neg (by omega),if_neg (by omega),if_pos (by omega),
        Nat.add_sub_cancel_left,Array.getElem?_eq_getElem hi]
      rfl
  have right : Rep S (.pair (wrap w 4)) (put (a,xs)) := by
    exact .pair (by rw [wrap_val (by omega)]; omega) (hh 4 (by decide))
      (by rw [wrap_val (by omega)]; exact hh 5 (by decide)) ra rx
  change Rep S (.pair (wrap w 0)) _
  exact .pair (by rw [wrap_zero]; omega) (hh 0 (by decide))
    (by rw [wrap_zero]; exact hh 1 (by decide)) left right

end Heap

def checked (n : Nat) (p : Graph → List Nat → Bool) (G : Graph) (xs : List Nat) :=
  if xs.length = n*n ∧ ∀ x ∈ xs, x ≤ (128*(n+1))^2 then p G xs else false

private theorem valid {q m : Nat} {xs : List Nat}
    (h : xs ∈ assignments (List.range q) m) : xs.length = m ∧ ∀ x ∈ xs, x < q := by
  induction m generalizing xs with
  | zero =>
    simp only [assignments,List.mem_singleton] at h
    simp [h]
  | succ m ih =>
    rw [assignments] at h
    obtain ⟨ys,hy,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp h
    obtain ⟨len,ok⟩ := ih hy
    refine ⟨by simp [len],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_range.mp hy'
    · exact ok _ hx

theorem correct_checked {n k : Nat} {p : Graph → List Nat → Bool} (hk : k ≤ n)
    (h : ∀ (G : Graph) (xs : List Nat), xs.length = n*n →
      (∀ x ∈ xs, x ≤ (128*(n+1))^2) → p G xs = answer n k G xs) :
    RAM.Correct (List.range (generate n).1.tab.q) (List.range n) k (checked n p) := by
  intro G
  obtain ⟨reject,hit⟩ := correct hk G
  constructor
  · intro no xs
    unfold checked
    split
    next hv => exact (h G xs hv.1 hv.2).trans (reject no xs)
    · rfl
  · intro yes
    have le : (generate n).1.tab.q ≤ (128*(n+1))^2 := by
      rw [generate_order]
      exact (Binary.sample_bounds n).2
    let s := assignments (List.range (generate n).1.tab.q) ((List.range n).length*(List.range n).length)
    have he : s.countP (checked n p G) = s.countP (answer n k G) := by
      apply List.countP_congr
      intro xs hx
      obtain ⟨len,ok⟩ := valid hx
      rw [List.length_range] at len
      have hx' : ∀ x ∈ xs, x ≤ (128*(n+1))^2 :=
        fun x hx => Nat.le_trans (Nat.le_of_lt (ok x hx)) le
      rw [checked, if_pos ⟨len,hx'⟩, h G xs len hx']
    change 128 * (s.length - s.countP (checked n p G)) < s.length
    rw [he]
    exact hit yes

/-- Count only actual machine outputs on the uniform sample space. -/
def OnTapes (n k q : Nat) (p : Graph → List Nat → Bool) : Prop :=
  ∀ G : Graph,
    let tapes := assignments (List.range q) (n*n)
    (¬ G.Colorable (List.range n) (n-k) → ∀ xs ∈ tapes, p G xs = false) ∧
    (G.Colorable (List.range n) (n-k) →
      128 * (tapes.length - tapes.countP (p G)) < tapes.length)

/-- The validity guard never changes the output on a sampled tape. -/
theorem on_tapes {n k q : Nat} {p : Graph → List Nat → Bool}
    (hq : q ≤ (128*(n+1))^2)
    (h : RAM.Correct (List.range q) (List.range n) k (checked n p)) :
    OnTapes n k q p := by
  intro G
  let tapes := assignments (List.range q) (n*n)
  have agree : ∀ xs ∈ tapes, checked n p G xs = p G xs := by
    intro xs hx
    obtain ⟨len,ok⟩ := valid hx
    have le : ∀ x ∈ xs, x ≤ (128*(n+1))^2 :=
      fun x hx' => Nat.le_trans (Nat.le_of_lt (ok x hx')) hq
    rw [checked,if_pos ⟨len,le⟩]
  have both := h G
  simp only [List.length_range] at both
  constructor
  · intro no xs hx
    exact (agree xs hx).symm.trans (both.1 no xs)
  · intro yes
    have eq : tapes.countP (checked n p G) = tapes.countP (p G) := by
      apply List.countP_congr
      intro xs hx
      rw [agree xs hx]
    change 128 * (tapes.length - tapes.countP (p G)) < tapes.length
    rw [← eq]
    exact both.2 yes

end DualColoring.Uniform.Bounded
