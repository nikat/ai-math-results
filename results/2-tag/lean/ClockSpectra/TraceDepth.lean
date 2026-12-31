import ClockSpectra.TraceWords

/-!
# Sharp finite depth for the two same-stripe matrices

A token product need only fix the first d levels of the tree. The optimal
d depends on the matrix and the two source lengths modulo four.
In the order even/even, even/odd, odd/even, odd/odd the worst depths are
4, 2, 5, 1 for the first matrix and 2, 5, 4, 1 for the second.
-/
namespace ClockSpectra.Trace
variable {P : Rules} {a b d : Nat} {s : Side}

def fixes (P : Rules) : Nat → Word → Bool
  | 0, _ => true
  | d+1, w => !parity w && [false,true].all fun x => fixes P d (sweep P x w)

theorem fixes_iff (P : Rules) (d : Nat) (w : Word) :
    fixes P d w = true ↔ ∀ p, p.length ≤ d → feed P w p = p := by
  induction d generalizing w with
  | zero =>
    simp only [fixes,Nat.le_zero,List.length_eq_zero_iff]
    simp [feed]
  | succ d ih =>
    simp only [fixes,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,ih]
    constructor
    · rintro ⟨h,g⟩ (_|⟨x,p⟩) hp
      · rfl
      · rw [feed,h,Bool.xor_false,g x (by cases x <;> simp) p (by simp_all)]
    · intro h
      have hz : parity w = false := by simpa [feed] using h [false] (by simp)
      exact ⟨hz,fun x _ p hp => (List.cons.inj (h (x::p) (by simpa using hp))).2⟩

private def levels (P : Rules) (d : Nat) := witnessed P (fun w => fixes P d w = true)

private theorem layers (h : Pattern P a b) (hs : StripeLaw P s) (ha : Additive s) :
    Tower (levels P) a b (extraA P) (extraB P) s := by
  intro n
  apply witness_layer h hs ha
  intro w hw
  simp only [fixes,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hw
  exact ⟨hw.1,fun x => hw.2 x (by cases x <;> simp)⟩

/-- u and v are the source lengths minus one. -/
def depth (a u v : Nat) :=
  if u%2=0 ∧ v%2=0 then 1
  else if a=1 then (if v%2=0 then 2 else if u%2=1 then (if (u+v)%4=0 then 4 else 3) else 5)
  else if u%2=v%2 then 2 else if u%2=0 then (if u%4=0 then 4 else 3) else 5

variable {F : Nat → Family} {k l m u v : Nat}

private theorem initial (h : Tower F a b u v s) (hu : u%2=0) (hv : v%2=0)
    (hw : F 1 k l m) : m%2 = 0 := by
  have uk : (u*k)%2 = 0 := by rw [m2,hu]; simp
  have vl : (v*l)%2 = 0 := by rw [m2,hv]; simp
  have := even (h 0) hw
  omega

private theorem first_bound {σ : Bool} (h : Tower F 1 2 u v (pairedA σ))
    (hw : F (depth 1 u v) k l m) : m%2 = 0 := by
  unfold depth at hw
  split at hw
  next hp => exact initial h hp.1 hp.2 hw
  simp only [ite_true] at hw
  split at hw
  next hv =>
    have hv' (j) : (v*j)%2 = 0 := by rw [m2,hv]; simp
    have hr := relation_two (d := 0) h hw
    rw [Nat.one_mul,Nat.mul_add,Nat.mul_left_comm u 2] at hr
    have := even (h 1) hw
    have := hv' k
    have := hv' l
    omega
  split at hw
  · have hd := paired_first (d := 0) h (Or.inr (by omega))
    split at hw
    · exact hd.2 hw
    have hr := hd.1 hw
    rw [Nat.mul_add,Nat.mul_left_comm u 2,Nat.one_mul,Nat.add_right_comm,← Nat.add_mul] at hr
    have hk : ((u+v)*k)%4 = (2*k)%4 := by rw [m4,show (u+v)%4=2 by omega]
    have hl : (u*l)%2 = l%2 := by rw [m2,show u%2=1 by omega,Nat.one_mul]
    have hf : (u*k)%2 = k%2 := by rw [m2,show u%2=1 by omega,Nat.one_mul]
    have hg : (v*l)%2 = l%2 := by rw [m2,show v%2=1 by omega,Nat.one_mul]
    have := even (h 2) hw
    omega
  · exact (paired_first h (Or.inl rfl)).2 hw

private theorem second_bound (h : Tower F 2 1 u v pairedB)
    (hw : F (depth 2 u v) k l m) : m%2 = 0 := by
  unfold depth at hw
  split at hw
  next hp => exact initial h hp.1 hp.2 hw
  simp only [show ¬ 2=1 by decide,ite_false] at hw
  split at hw
  next eq =>
    have ul : (u*l)%2 = (v*l)%2 := by rw [m2,eq,← m2]
    have hr := relation_two (d := 0) h hw
    rw [Nat.one_mul,Nat.mul_add,Nat.mul_left_comm v 2] at hr
    have := even (h 1) hw
    omega
  split at hw
  · have hd := paired_second (d := 0) h (Or.inr (by assumption))
    split at hw
    · exact hd.2 hw
    have hr := hd.1 hw
    rw [Nat.one_mul,Nat.mul_add,← Nat.mul_assoc v 2,Nat.add_right_comm,← Nat.add_mul] at hr
    have hk : ((u+v*2)*k)%4 = 0 := by rw [m4,show (u+v*2)%4=0 by omega]; simp
    have hl : (u*l)%4 = (2*l)%4 := by rw [m4,show u%4=2 by omega]
    have hf : (u*k)%2 = 0 := by rw [m2,show u%2=0 by omega]; simp
    have hg : (v*l)%2 = l%2 := by rw [m2,show v%2=1 by omega,Nat.one_mul]
    have := even (h 2) hw
    omega
  · exact (paired_second h (Or.inl rfl)).2 hw

/-- The repeated source letter does not occur once on each stripe. -/
def Paired (P : Rules) (a : Nat) :=
  if a=1 then (stripe false (P 1)).count 0 ≠ 1 else (stripe false (P 0)).count 1 ≠ 1

theorem lawA (h : Pattern P 1 2) (hp : Paired P 1) : ∃ σ, StripeLaw P (pairedA σ) := by
  change (stripe false (P 1)).count 0 ≠ 1 at hp
  have he := Binary.count_stripe 1 (P 1)
  rw [h.bb] at he
  rcases first_laws h with hs|hs|hs
  · have g := hs 1 false
    change (stripe false (P 1)).count 0 + (stripe false (P 1)).count 1 = 1 at g
    omega
  · have g := hs 1 false
    change (stripe false (P 1)).count 0 = (stripe false (P 1)).count 1 + 1 at g
    omega
  · exact hs

theorem lawB (h : Pattern P 2 1) (hp : Paired P 2) : StripeLaw P pairedB := by
  rcases second_laws h with hs|hs
  · exact False.elim (hp (hs 0 false))
  · exact hs

theorem addA (σ : Bool) : Additive (pairedA σ) := by
  cases σ <;> simp only [Additive,pairedA,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> intros <;> first | trivial | omega

theorem addB : Additive pairedB := by
  unfold Additive pairedB; constructor <;> intros <;> omega

/-- The d-bit action, with no boundedness assumption. -/
theorem finite_even (h : Pattern P a b) (mat : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1))
    (hp : Paired P a) (w : Word)
    (fix : ∀ p, p.length ≤ depth a (extraA P) (extraB P) → feed P (w.flatMap P) p = p) :
    w.length%2 = 0 := by
  have hw : levels P (depth a (extraA P) (extraB P)) (w.count 0) (w.count 1) w.length :=
    ⟨w,rfl,rfl,rfl,(fixes_iff ..).mpr fix⟩
  rcases mat with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨σ,hs⟩ := lawA h hp
    exact first_bound (layers h hs (addA σ)) hw
  · exact second_bound (layers h (lawB h hp) addB) hw

private def exampleRows (first x y : Bool) : Rules := fun i =>
  if i=0 then
    if first then (if x then [0,1,2] else [0,1])
    else if x then [0,1,2,1,2] else [0,1,2,1]
  else if i=1 then
    if first then (if y then [0,2,0] else [0,2,0,2])
    else if y then [2,2,0,2,2] else [0,2]
  else [2]

private def exampleWord (first x y : Bool) : Word :=
  if first && x && !y then [0,0,1,2,0,0,2,2,2]
  else if !first && !x && y then [0,0,0,1,2,0,1,0,1]
  else if !first && x && !y then [0,0,1] else [0]

def uniformDepth (first x y : Bool) : Nat :=
  if first then (if x then (if y then 1 else 5) else if y then 2 else 4)
  else if x then (if y then 1 else 4) else if y then 5 else 2

/-- Each of the eight uniform depth bounds is necessary. Both source
length parities are prescribed. The examples use at most nine tokens. -/
theorem depth_sharp (first x y : Bool) :
    let a := if first then 1 else 2
    let b := if first then 2 else 1
    ∃ (P : Rules) (w : Word), Pattern P a b ∧ Paired P a ∧
      0 < (P 0).count 2 + (P 1).count 2 ∧ parity (P 0) = x ∧ parity (P 1) = y ∧
      depth a (extraA P) (extraB P) = uniformDepth first x y ∧ w.length ≤ 9 ∧ w.length%2=1 ∧
      ∀ p, p.length ≤ depth a (extraA P) (extraB P) - 1 → feed P (w.flatMap P) p = p := by
  dsimp only
  refine ⟨exampleRows first x y, exampleWord first x y, ⟨?_,?_,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,(fixes_iff ..).mp ?_⟩
  all_goals cases first <;> cases x <;> cases y <;> try unfold Paired
  all_goals decide +kernel

end ClockSpectra.Trace
