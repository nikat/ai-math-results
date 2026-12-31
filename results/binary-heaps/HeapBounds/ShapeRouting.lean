import HeapBounds.NavLength
import HeapBounds.ShapePath
import HeapBounds.TailTerminal

/-!
# Unequal splits in the supplementary construction

The root comparison selects a child in proportion to its number of
keys. Every low emission redraws the choice. Work with finite laws
of the incoming words, including the vacant fill at each split.
-/
namespace HeapBounds.Terminal.Distribution
open Truncation.Routing Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false

def point (u : Word) : Distribution where
  words := {u}
  p := fun _ => 1
  nonneg := by intros; norm_num
  mass := by simp

theorem E_point (u : Word) (f : Pay) : (point u).E f = f u := by simp [point,E]

theorem mono (μ : Distribution) {f g : Pay} (h : ∀ w, f w ≤ g w) : μ.E f ≤ μ.E g :=
  sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w) (μ.nonneg w hw)

theorem positive (μ : Distribution) {f : Pay} (h : ∀ w, 0 ≤ f w) : 0 ≤ μ.E f :=
  (μ.const 0).symm.le.trans (μ.mono h)

def density (μ : Distribution) (w : Word) := if w ∈ μ.words then μ.p w else 0

theorem density_nonneg (μ : Distribution) (w : Word) : 0 ≤ μ.density w := by
  unfold density
  split
  · apply μ.nonneg; assumption
  · exact le_rfl

theorem extend (μ : Distribution) {s : Finset Word} (h : μ.words ⊆ s) (f : Pay) :
    ∑ w ∈ s, μ.density w * f w = μ.E f := by
  rw [← sum_subset h (fun i _ hi => by simp [density,hi])]
  exact sum_congr rfl fun w hw => by simp [density,hw]

def blend (r : ℝ) (p : 0 ≤ r) (q : r ≤ 1) (μ ν : Distribution) : Distribution where
  words := μ.words ∪ ν.words
  p := fun w => r*μ.density w + (1-r)*ν.density w
  nonneg := fun w _ => add_nonneg (mul_nonneg p (μ.density_nonneg w))
    (mul_nonneg (sub_nonneg.mpr q) (ν.density_nonneg w))
  mass := by
    have a := μ.extend (subset_union_left (s₂:=ν.words)) (fun _ => 1)
    have b := ν.extend (subset_union_right (s₁:=μ.words)) (fun _ => 1)
    simp only [mul_one,const] at a b
    rw [sum_add_distrib,← mul_sum,← mul_sum,a,b]
    ring

theorem E_blend (r : ℝ) (p : 0 ≤ r) (q : r ≤ 1) (μ ν : Distribution) (f : Pay) :
    (blend r p q μ ν).E f = r*μ.E f + (1-r)*ν.E f := by
  change ∑ w ∈ μ.words ∪ ν.words, (r*μ.density w+(1-r)*ν.density w)*f w = _
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [μ.extend subset_union_left,ν.extend subset_union_right]

def bind (μ : Distribution) (f : Word → Distribution) : Distribution where
  words := μ.words.biUnion fun w => (f w).words
  p := fun z => μ.E (fun w => (f w).density z)
  nonneg := fun z _ => μ.positive fun w => (f w).density_nonneg z
  mass := by
    simp only [E]
    rw [sum_comm]
    apply Eq.trans _ μ.mass
    apply sum_congr rfl
    intro w hw
    rw [← mul_sum]
    have sub : (f w).words ⊆ μ.words.biUnion (fun u => (f u).words) :=
      fun z hz => mem_biUnion.mpr ⟨w,hw,hz⟩
    have a := (f w).extend sub (fun _ => 1)
    simp only [mul_one,const] at a
    rw [a,mul_one]

theorem E_bind (μ : Distribution) (f : Word → Distribution) (g : Pay) :
    (μ.bind f).E g = μ.E (fun w => (f w).E g) := by
  simp only [E,bind,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  have sub : (f w).words ⊆ μ.words.biUnion (fun u => (f u).words) :=
    fun z hz => mem_biUnion.mpr ⟨w,hw,hz⟩
  rw [← mul_sum,(f w).extend sub]
  rfl

end
end HeapBounds.Terminal.Distribution

namespace HeapBounds.SideRouting
open Truncation.Routing Terminal Terminal.Distribution ShapeCost
noncomputable section
set_option maxHeartbeats 1800000
set_option Elab.async false

/-- Parameter s is the fraction of keys in the child being followed.
    A low input emits a high with probability r. -/
structure Branch where
  s : ℝ
  r : ℝ
  s0 : 0 ≤ s
  s1 : s ≤ 1
  r0 : 0 ≤ r
  r1 : r ≤ 1

namespace Branch
variable (b : Branch)

/-- Execute the remaining letters in order, retaining the direction on
    every high emission. -/
def flow : Word → State → Distribution
  | [], z => point z.2
  | true :: w, z => flow w (z.1,emit z true)
  | false :: w, z =>
    blend b.r b.r0 b.r1 (flow w (z.1,emit z true))
      (blend b.s b.s0 b.s1 (flow w (true,emit z false)) (flow w (false,emit z false)))

/-- Use u if the other child is selected and v if ours is selected. -/
def choose (w u v : Word) :=
  blend b.s b.s0 b.s1 (b.flow w (true,v)) (b.flow w (false,u))

def price (f : Pay) (w u v : Word) := (b.choose w u v).E f

def deliver (w : Word) := b.choose (false::w) [] []
def child (μ : Distribution) := μ.bind b.deliver

theorem child_price (μ : Distribution) (f : Pay) :
    (b.child μ).E f = μ.E (fun w => b.price f (false::w) [] []) :=
  E_bind _ _ _

theorem empty (f : Pay) (u v : Word) :
    b.price f [] u v = b.s*f v + (1-b.s)*f u := by
  simp only [price,choose,E_blend,flow,E_point]

theorem upper (f : Pay) (w u v : Word) :
    b.price f (true::w) u v = b.price f w u (v++[true]) := by
  simp [price,choose,flow,emit]

theorem lower (f : Pay) (w u v : Word) :
    b.price f (false::w) u v =
      b.r*b.price f w u (v++[true]) +
        (1-b.r)*(b.s*b.price f w (v++[false]) (v++[false]) + (1-b.s)*b.price f w u u) := by
  simp [price,choose,flow,emit,E_blend]
  ring

def reward (x y : ℝ) : Word → ℝ
  | [] => 0
  | true::w => x + reward x y w
  | false::w => y + reward x y w

theorem first {f : Pay} {x y : ℝ}
    (a : ∀ v, f (v++[true]) = f v+x) (c : ∀ v, f (v++[false]) = f v+y)
    (w u v : Word) :
    b.price f w u v = b.s*f v+(1-b.s)*f u+b.s*reward x (b.r*x+(1-b.r)*y) w := by
  induction w generalizing u v with
  | nil => simp [empty,reward]
  | cons t w ih =>
    cases t
    · rw [lower,ih,ih,ih,a,c,reward]
      ring
    · rw [upper,ih,a,reward]
      ring

theorem reward_len (w : Word) : reward 1 1 w = len w := by
  induction w with
  | nil => simp [reward,len]
  | cons t w ih => cases t <;> simp [reward,ih,len,add_comm]

theorem length (w : Word) :
    b.price len (false::w) [] [] = b.s*(1+len w) := by
  have x (v : Word) (a : Bool) : len (v++[a]) = len v+1 := by simp [len]
  rw [first b (fun v => x v true) (fun v => x v false),
    show b.r*1+(1-b.r)*1 = 1 by ring,reward_len]
  simp [len, add_comm]

def count (w : Word) : ℝ := w.count true

theorem reward_count (w : Word) (r : ℝ) :
    reward 1 r w = (1-r)*count w+r*len w := by
  induction w with
  | nil => simp [reward,len,count]
  | cons t w ih =>
    cases t <;> simp [reward,ih,len,count] <;> ring

theorem highs (w : Word) :
    b.price count (false::w) [] [] = b.s*((1-b.r)*count w + b.r*(1+len w)) := by
  have x (v : Word) : count (v++[true]) = count v+1 := by simp [count,List.count_append]
  have y (v : Word) : count (v++[false]) = count v+0 := by simp [count,List.count_append]
  rw [first b x y,show b.r*1+(1-b.r)*0 = b.r by ring,reward_count]
  simp [count,len,add_comm]

end Branch

def square (w : Word) := (len w)^2

namespace Branch
variable (b : Branch)

private theorem emit_len (z : State) (t : Bool) : (emit z t).length ≤ z.2.length+1 := by
  rcases z with ⟨_ | _,u⟩ <;> simp [emit]

private theorem support {n : ℕ} {f g : Pay} (bound : ∀ v : Word, v.length ≤ n → f v ≤ g v)
    (w : Word) (z : State) (hz : z.2.length+w.length ≤ n) :
    (b.flow w z).E f ≤ (b.flow w z).E g := by
  induction w generalizing z with
  | nil =>
    rw [flow,E_point,E_point]
    exact bound _ (by simpa using hz)
  | cons t w ih =>
    rw [List.length_cons] at hz
    have p (c d : Bool) : (b.flow w (c,emit z d)).E f ≤ (b.flow w (c,emit z d)).E g := by
      apply ih
      have h := emit_len z d
      simp only
      omega
    cases t
    · simp only [flow,E_blend]
      exact add_le_add (mul_le_mul_of_nonneg_left (p _ _) b.r0)
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (p _ _) b.s0)
          (mul_le_mul_of_nonneg_left (p _ _) (sub_nonneg.mpr b.s1))) (sub_nonneg.mpr b.r1))
    · rw [flow]
      exact p _ _

theorem second (w : Word) :
    b.price square (false::w) [] [] ≤ b.s*(1+len w)^2 := by
  have h : ∀ v : Word, v.length ≤ (false::w).length → square v ≤ (1+len w)*len v := by
    intro v hv
    have l : len v ≤ 1+len w := by
      unfold len
      rw [add_comm]
      exact_mod_cast (show v.length ≤ w.length+1 by simpa using hv)
    rw [square,sq]
    exact mul_le_mul_of_nonneg_right l (by unfold len; positivity)
  have a : b.price square (false::w) [] [] ≤
      b.price (fun v => (1+len w)*len v) (false::w) [] [] := by
    simp only [price,choose,E_blend]
    exact add_le_add (mul_le_mul_of_nonneg_left (b.support h _ _ (by simp)) b.s0)
      (mul_le_mul_of_nonneg_left (b.support h _ _ (by simp)) (sub_nonneg.mpr b.s1))
  apply a.trans
  unfold price
  rw [Distribution.scale]
  change (1+len w)*b.price len (false::w) [] [] ≤ _
  rw [length]
  exact le_of_eq (by ring)

theorem mean (μ : Distribution) :
    (b.child μ).E len = b.s*(1+μ.E len) := by
  rw [child_price]
  simp only [length]
  rw [Distribution.scale,Distribution.add,Distribution.const]

theorem square_bound (μ : Distribution) :
    (b.child μ).E square ≤ b.s*(1+2*μ.E len+μ.E square) := by
  rw [child_price]
  apply (μ.mono b.second).trans
  have h (w : Word) : (1+len w)^2 = 1+2*len w+square w := by unfold square; ring
  simp only [h]
  rw [Distribution.scale, Distribution.add,Distribution.add,Distribution.const,Distribution.scale]

theorem high_mean (μ : Distribution) :
    (b.child μ).E count = b.s*((1-b.r)*μ.E count + b.r*(1+μ.E len)) := by
  rw [child_price]
  simp only [highs]
  rw [Distribution.scale,Distribution.add,Distribution.scale,Distribution.scale,Distribution.add,
    Distribution.const]

/-- Equal siblings recover the original perfect routing operator. -/
def symmetric (m : ℕ) : Branch where
  s := 1/2
  r := ph m
  s0 := by norm_num
  s1 := by norm_num
  r0 := ph_nonneg m
  r1 := by linarith only [ph_pl m,pl_nonneg m]

theorem flow_symmetric (m : ℕ) (f : Pay) (w : Word) (z : State) :
    ((symmetric m).flow w z).E f = scan m w (fun x => f x.2) z := by
  induction w generalizing z with
  | nil => rw [flow,E_point]; rfl
  | cons a w ih =>
    cases a
    · have e : pl m = (1-ph m)/2 := by linarith only [ph_pl m]
      simp only [flow,E_blend,ih,scan,next,Bool.false_eq_true,ite_false,e]
      simp only [symmetric]
      ring
    · simpa [flow,scan,next] using ih (z.1,emit z true)

theorem equal (m : ℕ) (f : Pay) (w : Word) :
    ((symmetric m).deliver w).E f = route m f w := by
  simp only [deliver,choose,E_blend,flow_symmetric,route]
  simp only [symmetric]
  ring

end Branch

open Upper.Nav

namespace Branch
variable (b : Branch)

/-- The final emitted high, if any, is routed to the selected child.
    The other child's last letter could only have been low. -/
theorem ending (w u v : Word) (hu : lastHigh u = 0) :
    b.price lastHigh w u v = b.s *
      (if w = [] then lastHigh v else b.r + (1-b.r)*lastHigh w) := by
  induction w generalizing u v with
  | nil => simp [empty,hu]
  | cons t w ih =>
    cases t
    · rw [lower, ih _ _ hu, ih _ _ (by simp [snoc]), ih _ _ hu]
      cases w <;> simp [lastHigh,snoc,hu] <;> ring
    · rw [upper,ih _ _ hu]
      cases w <;> simp [lastHigh,snoc]

theorem last_mean (μ : Distribution) :
    (b.child μ).E lastHigh = b.s*(b.r+(1-b.r)*μ.E lastHigh) := by
  have h (w : Word) : b.price lastHigh (false::w) [] [] =
      b.s*(b.r+(1-b.r)*lastHigh w) := by
    rw [ending _ _ _ _ (by rfl)]
    cases w <;> simp [lastHigh]
  rw [child_price]
  simp only [h]
  rw [Distribution.scale,Distribution.add,Distribution.const,Distribution.scale]

def other : Branch where
  s := 1-b.s
  r := b.r
  s0 := sub_nonneg.mpr b.s1
  s1 := sub_le_self _ b.s0
  r0 := b.r0
  r1 := b.r1

theorem length_split (μ : Distribution) :
    (b.child μ).E len+(b.other.child μ).E len = 1+μ.E len := by
  rw [mean,mean]
  simp only [other]
  ring

theorem final_split (μ : Distribution) :
    (b.child μ).E lastHigh+(b.other.child μ).E lastHigh = b.r+(1-b.r)*μ.E lastHigh := by
  rw [last_mean,last_mean]
  simp only [other]
  ring

end Branch

/-- The invariant at a path node with j edges left. Counting all highs
    controls both a final high and the occurrence of any high. -/
structure Ready (j : ℕ) (μ : Distribution) : Prop where
  first : μ.E len ≤ 3
  second : μ.E square ≤ 21
  rare : μ.E Branch.count ≤ 1/2^(j+1)

namespace Ready
variable {j : ℕ} {μ : Distribution}

theorem start (s : ℕ) : Ready s (point []) where
  first := by rw [E_point]; norm_num [len]
  second := by rw [E_point]; norm_num [square,len]
  rare := by rw [E_point]; simp [Branch.count]

theorem chance (a : Ready j μ) : μ.E high ≤ 1/2^(j+1) := by
  apply le_trans _ a.rare
  apply μ.mono
  intro w
  unfold high Branch.count
  split
  · rename_i h
    have : 0 < w.count true := List.count_pos_iff.mpr h
    exact_mod_cast this
  · positivity

theorem last (a : Ready j μ) : μ.E lastHigh ≤ 1/2^(j+1) := by
  apply le_trans _ a.chance
  apply μ.mono
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [high,lastHigh]
  | append_singleton w t ih =>
    cases t <;> simp [snoc,high]
    split <;> norm_num

theorem step (a : Ready (j+1) μ) (b : Branch) (small : b.s ≤ 3/4)
    (low : b.r ≤ 1/(512*2^j)) : Ready j (b.child μ) := by
  have nonneg : 0 ≤ μ.E len := μ.positive (by intro w; unfold len; positivity)
  have n : 0 ≤ μ.E Branch.count :=
    μ.positive (by intro w; unfold Branch.count; positivity)
  constructor
  · rw [b.mean]
    exact (mul_le_mul_of_nonneg_left (show 1+μ.E len ≤ 4 by linarith only [a.first]) b.s0).trans
      (by linarith only [small])
  · apply (b.square_bound μ).trans
    have s : 1+2*μ.E len+μ.E square ≤ 28 := by linarith only [a.first,a.second]
    apply (mul_le_mul_of_nonneg_left s b.s0).trans
    linarith only [small]
  · rw [b.high_mean]
    have x := mul_nonneg (sub_nonneg.mpr b.r1) n
    have y := mul_nonneg b.r0 (show 0 ≤ 1+μ.E len by positivity)
    have h := mul_le_mul_of_nonneg_right b.s1 (add_nonneg x y)
    have p : b.r*(1+μ.E len) ≤ b.r*4 :=
      mul_le_mul_of_nonneg_left (by linarith only [a.first]) b.r0
    have d : 1/(2:ℝ)^(j+1+1)+4*(1/(512*2^j)) ≤ 1/2^(j+1) := by
      rw [pow_succ,pow_succ]
      field_simp
      norm_num
    linarith only [h,p,mul_nonneg b.r0 n,a.rare,low,d]

end Ready

/-- The actual sizes of one split. Here m is the original input size
    plus one. At this node j+1 more edges remain on the incomplete path. -/
def x (m j : ℕ) := residue m (j+1+9)
def depth (m j : ℕ) := if x m j < 1/2 then j else j+1

theorem depth_digit (m j : ℕ) : (depth m j:ℝ) = j + digit (x m j) := by
  unfold depth digit
  split <;> simp

theorem depth_range (m j : ℕ) : j ≤ depth m j ∧ depth m j ≤ j+1 := by
  unfold depth
  split <;> omega

theorem depth_volume (m j : ℕ) : Path.side m j = 512*2^depth m j := by
  unfold depth x Path.side
  split <;> rw [pow_add] <;> ring

def rootRate (m j : ℕ) := 1/((Path.volume m (j+1):ℝ)-1)

theorem rate_bounds (m j : ℕ) :
    0 ≤ rootRate m j ∧ rootRate m j ≤ 1/(512*2^j) ∧ rootRate m j ≤ 1 := by
  have p : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have d : (512:ℝ)*2^j ≤ (Path.volume m (j+1):ℝ)-1 := by
    rw [Path.volume_real,pow_succ]
    linarith only [p,mul_nonneg (show (0:ℝ) ≤ 2^j by positivity) (unit m (j+1+9)).1]
  have v : (1:ℝ) ≤ (Path.volume m (j+1):ℝ)-1 := by linarith only [p,d]
  rw [rootRate]
  exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le (by positivity) d,
    (div_le_iff₀ (by linarith : (0:ℝ) < (Path.volume m (j+1):ℝ)-1)).mpr (by linarith)⟩

def splitAt (m j : ℕ) : Branch where
  s := Path.share j (x m j)
  r := rootRate m j
  s0 := (by norm_num : (0:ℝ) ≤ 1/4).trans
    (Path.share_bounds j (unit m _).1 (unit m _).2).1
  s1 := (Path.share_bounds j (unit m _).1 (unit m _).2).2.1.trans (by norm_num)
  r0 := (rate_bounds m j).1
  r1 := (rate_bounds m j).2.2

theorem split_actual (m j : ℕ) :
    (splitAt m j).s = ((Path.side m j:ℝ)-1)/((Path.volume m (j+1):ℝ)-2) ∧
    (splitAt m j).r = 1/((Path.volume m (j+1):ℝ)-1) :=
  ⟨(Path.sizes m j).2, rfl⟩

theorem split_ready (m j : ℕ) {μ : Distribution} (ok : Ready (j+1) μ) :
    Ready j ((splitAt m j).child μ) ∧ Ready j ((splitAt m j).other.child μ) := by
  obtain ⟨l,u,_⟩ := Path.share_bounds j (unit m (j+1+9)).1 (unit m (j+1+9)).2
  refine ⟨ok.step _ u (rate_bounds m j).2.1, ok.step _ ?_ (rate_bounds m j).2.1⟩
  change 1-Path.share j (residue m (j+1+9)) ≤ 3/4
  linarith only [l]

/-- The moment and exceptional-event hypotheses in the terminal lemma
    follow directly from unequal routing at the indicated sizes. -/
theorem side_price {f : Pay} {L : ℝ} (h : Lipschitz f L) :
    ∃ a c : ℝ, |a| ≤ L ∧ ∀ (m j : ℕ) (μ : Distribution), Ready (j+1) μ →
      let ν := (splitAt m j).child μ
      let d := depth m j
      |ν.E (total f d) - 2^d*c - a*(ν.E len-1)| ≤ 163*L*rate d := by
  obtain ⟨a,c,b,t⟩ := Terminal.affine h
  refine ⟨a,c,b,fun m j μ ok => ?_⟩
  let ν := (splitAt m j).child μ
  have r := (split_ready m j ok).1
  have p : ν.E high ≤ 1/2^depth m j :=
    r.chance.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (depth_range m j).2))
  simpa only [rate,show (162:ℝ)+1=163 by norm_num] using
    t (depth m j) ν 1 (by norm_num) r.second p

#print axioms Branch.mean
#print axioms Branch.square_bound
#print axioms Branch.high_mean
#print axioms Branch.last_mean
#print axioms Branch.equal
#print axioms split_actual
#print axioms split_ready
#print axioms side_price

end
end HeapBounds.SideRouting
