import ClockSpectra.ProfileCheck

/-!
# Growth obstructions in two productive tokens

The section and the output prefix are computed together. Physical expansion
commutes with taking sections. Under mutual dependence any nonempty bounded
product would bound the entire orbit of each fixed token word.
-/
namespace ClockSpectra.Profile.Growth

variable {P : Rules} {g : Pair}

def image (g : Pair) (w : Word) : Word → Word
  | [] => w
  | x::p => image g (child g x w) p

def out (g : Pair) (w : Word) : Word → Word
  | [] => []
  | x::p => (x ^^ root g w) :: out g (child g x w) p

theorem child_join (g : Pair) (u v : Word) (x : Bool) :
    child g x (u ++ v) = child g x u ++ child g (x ^^ root g u) v := by
  induction u generalizing x with
  | nil => simp [child,root]
  | cons i u ih => simp [child,root,ih,List.append_assoc]

theorem image_join (g : Pair) (u v p : Word) :
    image g (u ++ v) p = image g u p ++ image g v (out g u p) := by
  induction p generalizing u v with
  | nil => rfl
  | cons x p ih => rw [image,child_join,ih]; rfl

theorem image_seq (g : Pair) (u p q : Word) :
    image g u (p ++ q) = image g (image g u p) q := by
  induction p generalizing u with
  | nil => rfl
  | cons x p ih => exact ih (child g x u)

theorem expand_image (he : P 2 = []) (u p : Word) :
    expand P (image (profile P) u p) = run P (expand P u) p := by
  induction p generalizing u with
  | nil => rfl
  | cons x p ih => rw [run,child_correct he,image,ih]

def limited (g : Pair) : Prop :=
  ∀ w : Word, ∃ B : Nat, ∀ p : Word, (image g w p).length ≤ B

def linked (g : Pair) : Bool :=
  [false,true].all fun i => [false,true].any fun x => decide ((!i) ∈ (g.get i).child x)

private theorem linked_step (h : linked g = true) (i : Bool) :
    ∃ x, (!i) ∈ child g x [i] := by
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp h i (by cases i <;> simp))
  exact ⟨x,by simpa [child] using of_decide_eq_true hx⟩

private theorem linked_ne (h : linked (profile P) = true) (i : Bool) :
    P (idx i) ≠ [] := by
  obtain ⟨x,hx⟩ := linked_step h i
  intro hn
  rw [child,proj,hn] at hx
  cases x <;> simp [row,Row.child,trim,stripe,child] at hx

private theorem bound_token {w : Word} (h : Bounded P (expand P w)) {i : Bool} (hi : i ∈ w) :
    Bounded P (P (idx i)) := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    change Bounded P (P (idx j) ++ expand P w) at h
    obtain ⟨a,b⟩ := bounded_append.mp h
    rcases List.mem_cons.mp hi with rfl|h'
    · exact a
    · exact ih b h'

theorem linked_limited (he : P 2 = []) (h : linked (profile P) = true) (i : Bool)
    (hi : Bounded P (P (idx i))) : limited (profile P) := by
  have both (j : Bool) : Bounded P (P (idx j)) := by
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    obtain ⟨x,hx⟩ := linked_step h i
    have eq : j = !i := by cases i <;> cases j <;> simp_all
    rw [eq]
    apply bound_token _ hx
    rw [← child_correct he,show expand P [i] = P (idx i) by simp [expand]]
    obtain ⟨B,hb⟩ := hi
    exact ⟨B,fun xs => hb (x::xs)⟩
  have all (v : Word) : Bounded P (expand P v) := by
    induction v with
    | nil => exact (realizes_nil P).1
    | cons j v ih => exact bounded_append.mpr ⟨both j,ih⟩
  have len (v : Word) : v.length ≤ (expand P v).length := by
    induction v with
    | nil => exact Nat.le_refl 0
    | cons j v ih =>
      have hj := List.length_pos_iff.mpr (linked_ne h j)
      change v.length+1 ≤ (P (idx j) ++ expand P v).length
      rw [List.length_append]
      omega
  intro w
  obtain ⟨B,hB⟩ := all w
  refine ⟨B,fun p => Nat.le_trans (len _) ?_⟩
  rw [expand_image he]
  exact hB p

theorem obstruction (h : linked g = true) (big : ¬limited g) : Resolved g .II 9 := by
  intro P he hg
  subst g
  apply Settled.weaken _ (by decide : 0 ≤ 9)
  apply noSuffix he
  intro m n ht
  obtain ⟨w,hw⟩ := expand_exists he ⟨n,ht⟩
  cases w with
  | nil =>
    funext j
    have hj := hw.2 (List.replicate j false)
    change parity (run P [] _) = _ at hj
    rw [run_nil_word,List.length_replicate] at hj
    exact hj.symm
  | cons i w => exact (big (linked_limited he h i (bound_token hw.1 (by simp)))).elim

end ClockSpectra.Profile.Growth
