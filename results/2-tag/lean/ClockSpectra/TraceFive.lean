import ClockSpectra.TracePairs

/-!
# Why five levels are necessary

On each token product the total flip two levels down equals the root
flip. The square of the odd source gives an adjacent pair. After the
first correction, another square gives a pair two sites apart.
-/
namespace ClockSpectra.Trace
open OddGeneral

variable {P : Rules} {w u v : Word}

def row2 (P : Rules) (w : Word) : Row := fun x y => bit P w [x,y]
def row3 (P : Rules) (w : Word) (x : Bool) : Row := fun y z => bit P w [x,y,z]

def Regular (P : Rules) := ∀ w, mass (row2 P w) = bit P w []

private theorem sums (P : Rules) (χ : Word → Bool) (hz : χ [] = false)
    (ha : ∀ u v, χ (u++v) = (χ u ^^ χ v)) (w : Word) :
    (χ (sweep P false w) ^^ χ (sweep P true w)) = χ (w.flatMap P) := by
  induction w with
  | nil => simp [sweep,hz]
  | cons i w ih =>
    simp only [sweep,Bool.false_eq_true,ite_false,ite_true,List.flatMap_cons,ha,← ih]
    rw [Bool.xor_assoc,Bool.xor_comm (χ (sweep P true w))]

private theorem level2 (P : Rules) (w : Word) :
    mass (row2 P w) = parity (((w.flatMap P).flatMap P).flatMap P) := by
  simp only [mass,row2,bit,flipAt,run,sums P parity rfl parity_append]
  exact sums P (fun u => parity (u.flatMap P)) rfl
    (fun u v => by rw [List.flatMap_append,parity_append]) _

private theorem extra (x m : Nat) (h : m%2=0) : (m*x)%2 = 0 := by rw [m2,h]; simp
private theorem extra' (x m : Nat) (h : m%2=1) : (m*x)%2 = x%2 := by rw [m2,h,Nat.one_mul]

private theorem regular {a b : Nat} (h : Pattern P a b)
    (mat : (a=1 ∧ b=2 ∧ extraA P%2=0 ∧ extraB P%2=1) ∨
      (a=2 ∧ b=1 ∧ extraA P%2=1 ∧ extraB P%2=0)) : Regular P := by
  intro w
  rw [level2]
  change parity (((w.flatMap P).flatMap P).flatMap P) = parity (w.flatMap P)
  let t := w.flatMap P
  let s := t.flatMap P
  have h1 := expansions h w
  have h2 := expansions h t
  have h3 := expansions h s
  simp only [parity]
  rcases mat with ⟨rfl,rfl,hu,hv⟩|⟨rfl,rfl,hu,hv⟩
  · have := extra (t.count 0) _ hu
    have := extra (s.count 0) _ hu
    have := extra' (t.count 1) _ hv
    have := extra' (s.count 1) _ hv
    dsimp only [s,t] at *
    congr 2; omega
  · have := extra' (t.count 0) _ hu
    have := extra' (s.count 0) _ hu
    have := extra (t.count 1) _ hv
    have := extra (s.count 1) _ hv
    dsimp only [s,t] at *
    congr 2; omega

theorem Regular.child (hr : Regular P) (w : Word) (x : Bool) :
    mass (row3 P w x) = bit P w [x] := by
  simpa only [mass,row2,row3,bit,flipAt,run,sweep_stripe] using hr (stripe x (w.flatMap P))

private theorem out1 (P : Rules) (w : Word) (x : Bool) :
    feed P (w.flatMap P) [x] = [x ^^ bit P w []] := rfl

private theorem out2 (P : Rules) (w : Word) (x y : Bool) :
    feed P (w.flatMap P) [x,y] = [x ^^ bit P w [],y ^^ bit P w [x]] := rfl

private theorem out3 (P : Rules) (w : Word) (x y z : Bool) :
    feed P (w.flatMap P) [x,y,z] =
      [x ^^ bit P w [],y ^^ bit P w [x],z ^^ bit P w [x,y]] := rfl


private theorem first_pair (hr : Regular P) (hw : bit P w [] = true)
    (hs : bit P w [false] = bit P w [true]) :
    ∃ f, Attain2 P f ∧ edge f := by
  refine ⟨row2 P (w++w),⟨w++w,by simp [parity_append],?_,fun _ _ => rfl⟩,?_⟩
  · apply idle2
    · simp [bit_join,feed]
    intro x
    rw [bit_join,out1,hw]
    cases x <;> simp [hs]
  intro x
  have hm := hr w
  rw [hw] at hm
  unfold mass row2 at hm
  unfold row2
  rw [bit_join,bit_join,out2,out2,hw]
  generalize bit P w [x] = c
  cases x <;> cases c <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,
    Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] at hm ⊢ <;> exact hm

private theorem clear2 (hr : Regular P) (hw : bit P w [] = false)
    (ha : ∀ f, mass f = false → Attain2 P f) :
    ∃ u : Word, parity u = parity w ∧ bit P u [] = false ∧
      (∀ x, bit P u [x] = bit P w [x]) ∧ ∀ x y, bit P u [x,y] = false := by
  obtain ⟨v,hv,gv,fv⟩ := ha (row2 P w) ((hr w).trans hw)
  refine ⟨v++w,by rw [parity_append,hv,Bool.false_xor],?_,?_,?_⟩
  · rw [gv.join w _ (by decide),gv [] (by decide),hw]; rfl
  · intro x
    rw [gv.join w _ (by simp),gv [x] (by simp),Bool.false_xor]
  · intro x y
    rw [gv.join w _ (by simp),fv,row2,Bool.xor_self]

private theorem second_pair (hr : Regular P) (hw : bit P w [] = false)
    (hs : (bit P w [false] ^^ bit P w [true]) = true)
    (hg : ∀ x y, bit P w [x,y] = false) :
    ∃ a f, Attain3 P a f ∧ edge f := by
  let a := bit P w [true]
  have ha : bit P w [a] = true := by
    unfold a
    cases h : bit P w [true] <;> simp_all only [Bool.xor_false]
  have hb (x : Bool) (hx : x ≠ a) : bit P w [x] = false := by
    unfold a at hx
    cases x <;> cases h : bit P w [true] <;> simp_all
  have eq (x y z) : bit P (w++w) [x,y,z] =
      (bit P w [x,y,z] ^^ bit P w [x,y ^^ bit P w [x],z]) := by
    rw [bit_join,out3,hw,hg,Bool.xor_false,Bool.xor_false]
  refine ⟨a,row3 P (w++w) a,⟨w++w,by simp [parity_append],?_,?_⟩,?_⟩
  · apply idle3
    · apply idle2
      · simp [bit_join,feed]
      intro x
      rw [bit_join,out1,hw,Bool.xor_false,Bool.xor_self]
    intro x y
    rw [bit_join,out2,hg,hg]; rfl
  · intro x y z
    split
    next hx => subst x; rfl
    next hx => rw [eq,hb x hx,Bool.xor_false,Bool.xor_self]
  · intro y
    have hm := hr.child w a
    rw [ha] at hm
    unfold mass row3 at hm
    unfold row3
    rw [eq,eq,ha]
    cases y <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,
      Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] at hm ⊢ <;> exact hm


private theorem start (hc : P 2 = [2]) (hj : parity u = true) (hu : bit P u [] = false)
    (ht : parity v = false) (hv : bit P v [] = false)
    (hs : (bit P v [false] ^^ bit P v [true]) = true) :
    ∃ w : Word, parity w = true ∧ Idle P 2 w := by
  have hex : ∃ w : Word, parity w = true ∧ bit P w [] = false ∧
      bit P w [false] = bit P w [true] := by
    by_cases eq : bit P u [false] = bit P u [true]
    · exact ⟨u,hj,hu,eq⟩
    refine ⟨u++v,by rw [parity_append,hj,ht]; rfl,by simp [bit_join,feed,hu,hv],?_⟩
    rw [bit_join,bit_join,out1,out1,hu,Bool.xor_false,Bool.xor_false]
    exact (by decide : ∀ a b c d : Bool, a ≠ b → (c ^^ d) = true → (a ^^ c) = (b ^^ d))
      _ _ _ _ eq hs
  obtain ⟨r,hp,hr,eq⟩ := hex
  cases he : bit P r [true]
  · exact ⟨r,hp,idle2 hr (fun x => by cases x <;> simp [eq,he])⟩
  refine ⟨r++[2,2],by rw [parity_append,hp]; rfl,idle2 ?_ ?_⟩
  · rw [bit_join,feed,hr,Bool.false_xor]
    simp [bit,flipAt,run,hc]
  · intro x
    rw [bit_join,out1,hr,Bool.xor_false]
    have hx : bit P r [x] = true := by cases x <;> simp [eq,he]
    rw [hx]
    cases x <;> simp [bit,flipAt,run,hc,sweep]

private theorem finish (hr : Regular P) (hw : parity w = true) (gw : Idle P 2 w)
    (h2 : ∀ f, mass f = false → Attain2 P f)
    (h3 : ∀ a f, mass f = false → Attain3 P a f) : OddFix P 4 := by
  obtain ⟨t,ht,gt,ft,et⟩ := clear2 hr (gw [] (by decide)) h2
  have hz (x) : bit P t [x] = false := (ft x).trans (gw [x] (by simp))
  have hi := idle3 (idle2 gt hz) et
  obtain ⟨u,hu,gu,fu⟩ := h3 false (row3 P t false) ((hr.child t false).trans (hz false))
  obtain ⟨v,hv,gv,fv⟩ := h3 true (row3 P t true) ((hr.child t true).trans (hz true))
  have he : Idle P 4 (u++(v++t)) := by
    apply idle4 (gu.mul (gv.mul hi))
    intro x y z
    rw [gu.join _ _ (by simp),gv.join _ _ (by simp),fu,fv]
    cases x <;> simp [row3]
  have hp : parity (u++(v++t)) = true := by simp [parity_append,hu,hv,ht,hw]
  exact ⟨_,by simpa [parity] using hp,(fixes_iff ..).mpr he.out⟩

private theorem five (hc : P 2 = [2]) (hr : Regular P) {i j : Fin 3}
    (hi : parity (P i) = true) (hj : parity (P j) = false)
    (he : parity ((P i).flatMap P) = false) : OddFix P 4 := by
  have ho : bit P [i] [] = true := by simpa [bit,flipAt,run] using hi
  have hs : bit P [i] [false] = bit P [i] [true] := by
    have hh := sums P parity rfl parity_append (P i)
    rw [he] at hh
    simpa [bit,flipAt,run] using hh
  obtain ⟨f,hf,ef⟩ := first_pair hr ho hs
  have h2 := span2 hc hf ef
  let v : Word := [i] ++ [2]
  have hv : bit P v [] = false := by
    rw [bit_join,feed,ho]
    simp [bit,flipAt,run,hc]
  have hpair : (bit P v [false] ^^ bit P v [true]) = true := by
    unfold v
    rw [bit_join,bit_join,out1,out1,ho,hs]
    have ht (x) : bit P [2] [x] = !x := by cases x <;> simp [bit,flipAt,run,sweep,hc]
    rw [ht,ht]
    cases bit P [i] [true] <;> rfl
  obtain ⟨q,_,hq,fq,eq⟩ := clear2 hr hv h2
  obtain ⟨a,g,hg,eg⟩ := second_pair hr hq (by rw [fq,fq]; exact hpair) eq
  have he' : bit P [j] [] = false := by simpa [bit,flipAt,run] using hj
  obtain ⟨w,hw,gw⟩ := start (v := v) hc rfl he' (by simp [v]) hv hpair
  exact finish hr hw gw h2 (span3 hc hg eg)


theorem fiveA (h : Pattern P 1 2) (hu : extraA P%2=0) (hv : extraB P%2=1) :
    OddFix P 4 := by
  have hi : parity (P 0) = true := by
    have := h.left_extra
    have := length_counts (P 0)
    have := h.aa
    have := h.ab
    simp only [parity,decide_eq_true_eq]
    omega
  have hj : parity (P 1) = false := by
    unfold extraB at hv
    simp only [parity,decide_eq_false_iff_not]
    omega
  apply five h.copy (regular h (Or.inl ⟨rfl,rfl,hu,hv⟩)) hi hj
  rw [parity,(expansions h _).2.2,h.aa,h.ab]
  simp only [parity,decide_eq_false_iff_not,decide_eq_true_eq,Nat.mul_one] at hi ⊢
  omega

theorem fiveB (h : Pattern P 2 1) (hu : extraA P%2=1) (hv : extraB P%2=0) :
    OddFix P 4 := by
  have hi : parity (P 1) = true := by
    have := h.right_extra
    have := length_counts (P 1)
    have := h.ba
    have := h.bb
    simp only [parity,decide_eq_true_eq]
    omega
  have hj : parity (P 0) = false := by
    unfold extraA at hu
    simp only [parity,decide_eq_false_iff_not]
    omega
  apply five h.copy (regular h (Or.inr ⟨rfl,rfl,hu,hv⟩)) hi hj
  rw [parity,(expansions h _).2.2,h.ba,h.bb]
  simp only [parity,decide_eq_false_iff_not,decide_eq_true_eq,Nat.mul_one,Nat.mul_zero] at hi ⊢
  omega

end ClockSpectra.Trace
