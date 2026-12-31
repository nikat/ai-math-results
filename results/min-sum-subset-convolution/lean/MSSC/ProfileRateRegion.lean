import MSSC.ProfileRateAudit

/-! Exact interpolation of the design table used by the machine. -/

namespace MSSC.Edition2.Profile
open Coordinate Lin Costs

def Encodes (d : Recipe) (r : Ray) (i j l : ℕ) (p : Point) (m : ℕ) : Prop :=
  get r (p1 d) = i ∧ get r (p2 d) = j ∧ get r (p3 d) = l ∧
  r .x = 3*scale*p.x ∧ r .y = 3*scale*p.y ∧ r .z = 3*scale*p.z ∧
  r .t = 3*scale*p.t ∧ r .eta = 3*scale*p.eta ∧ r .lam = 3*p.lam ∧
  r .count = m ∧ r .lam ≤ m*(3*scale)

theorem combine_matches {d : Recipe} {r s w : Ray} {p q u : Point}
    {i j l i' j' l' i'' j'' l'' : ℕ}
    (hr : matchesPoint d r i j l p) (hs : matchesPoint d s i' j' l' q)
    (hw : matchesPoint d w i'' j'' l'' u) (a b c : ℕ) :
    Encodes d (triple a b c r s w) (a*i+b*i'+c*i'') (a*j+b*j'+c*j'')
      (a*l+b*l'+c*l'') (combine a b c p q u) (a+b+c) := by
  obtain ⟨ri,rj,rl,rx,ry,rz,rt,re,rm,rn,rp⟩ := hr
  obtain ⟨si,sj,sl,sx,sy,sz,st,se,sm,sn,sp⟩ := hs
  obtain ⟨wi,wj,wl,wx,wy,wz,wt,we,wm,wn,wp⟩ := hw
  have bound : triple a b c r s w .lam ≤ (a+b+c)*(3*scale) := by
    simp only [triple,pair,one_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ rp)
      (Nat.mul_le_mul_left _ sp)) (Nat.mul_le_mul_left _ wp)
  unfold Encodes
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,bound⟩
  · simp only [triple,get_pair,ri,si,wi,one_mul]
  · simp only [triple,get_pair,rj,sj,wj,one_mul]
  · simp only [triple,get_pair,rl,sl,wl,one_mul]
  all_goals
    simp only [triple,pair,combine,one_mul,rx,ry,rz,rt,re,rm,rn,
      sx,sy,sz,st,se,sm,sn,wx,wy,wz,wt,we,wm,wn]
    ring

def multiple (i l j : ℕ) : ℕ :=
  if central i l j then 12 else if inner i l j then 678 else 119

theorem divisor_eq (i l j : ℕ) :
    divisor i l j = multiple i l j * (i+l+j) * scale := by
  unfold divisor multiple
  dsimp only
  by_cases h : central i l j
  · simp only [ite_eq_left h]
  simp only [ite_eq_right h]
  split <;> rfl

def selected (d : Recipe) (i l j : ℕ) : Ray :=
  let n := i+l+j
  let v := 2*(l-i)
  let w := j-l
  if central i l j then
    triple (12*n-(125*v+250*w)) (125*v) (250*w)
      (uniform d) (cutE d d.e) (cutF d d.f)
  else if inner i l j then
    triple (125*(6*n-(6*v+125*w))) (113*125*w) (6*(125*v+250*w-12*n))
      (cutE d edgeE) (cutF d edgeF) (endE d)
  else
    triple (125*(3*i)) (119*v) (6*v+125*w-6*n) (cutF d edgeF) (endE d) (endF d)

theorem central_passes {D : Design} {d : Recipe} (hc : centralTests D d = true) :
    Pass (center D d) (uniform d) ∧ Pass (center D d) (cutE d d.e) ∧
    Pass (center D d) (cutF d d.f) := by
  simp only [centralTests,Bool.and_eq_true] at hc
  exact ⟨pass_of_test hc.1.1,pass_of_test hc.1.2,pass_of_test hc.2⟩

theorem exterior_passes {D : Design} {d : Recipe} (he : exteriorTests D d = true) :
    Pass (exterior D d) (cutE d edgeE) ∧ Pass (exterior D d) (cutF d edgeF) ∧
    Pass (exterior D d) (endE d) ∧ Pass (exterior D d) (endF d) := by
  simp only [exteriorTests,Bool.and_eq_true] at he
  exact ⟨pass_of_test he.1.1.1,pass_of_test he.1.1.2,pass_of_test he.1.2,pass_of_test he.2⟩

theorem passes {D : Design} {d : Recipe} (hc : centralTests D d = true)
    (he : exteriorTests D d = true) (i l j : ℕ) :
    Valid (if central i l j then center D d else exterior D d) (selected d i l j) := by
  obtain ⟨u,a,b⟩ := central_passes hc
  obtain ⟨s,t,v,w⟩ := exterior_passes he
  unfold selected
  dsimp only
  split
  · exact (u.triple a b _ _ _).valid
  split
  · exact (s.triple t v _ _ _).valid
  · exact (t.triple v w _ _ _).valid

theorem realizes {D : Design} (hm : matchesAll (recipe D)) {i l j : ℕ}
    (hi : i ≤ l) (hl : l ≤ j) :
    Encodes (recipe D) (selected (recipe D) i l j)
      (multiple i l j * full * i) (multiple i l j * full * j)
      (multiple i l j * full * l) (numer D i l j) (multiple i l j * (i+l+j)) := by
  rcases hm with ⟨hu,hce,hcf,hoe,hof,he,hf⟩
  unfold selected numer multiple
  dsimp only
  by_cases hc : central i l j
  · simp only [ite_eq_left hc]
    unfold central at hc
    have h := combine_matches hu hce hcf (12*(i+l+j)-(125*(2*(l-i))+250*(j-l)))
      (125*(2*(l-i))) (250*(j-l))
    convert h using 1 <;> norm_num [full,scale] <;> omega
  simp only [ite_eq_right hc]
  unfold central at hc
  by_cases ho : inner i l j
  · simp only [ite_eq_left ho]
    unfold inner at ho
    have h := combine_matches hoe hof he (125*(6*(i+l+j)-(6*(2*(l-i))+125*(j-l))))
      (113*125*(j-l)) (6*(125*(2*(l-i))+250*(j-l)-12*(i+l+j)))
    convert h using 1 <;> norm_num [full,scale] <;> omega
  simp only [ite_eq_right ho]
  unfold inner at ho
  have h := combine_matches hof he hf (125*(3*i)) (119*(2*(l-i)))
    (6*(2*(l-i))+125*(j-l)-6*(i+l+j))
  convert h using 1 <;> norm_num [full,scale] <;> omega

theorem off_center {d : Recipe} {i l j : ℕ} (h : ¬ central i l j) :
    selected d i l j .lam = 0 ∧ selected d i l j .eta = 0 := by
  unfold selected
  simp only [ite_eq_right h]
  split <;> simp [triple,pair,cutE,cutF,endE,endF,vertex,edgeE,edgeF,limitE,limitF]

theorem multiple_pos (i l j : ℕ) : 0 < multiple i l j := by
  unfold multiple
  split
  · decide
  split <;> decide

/-- One fixed integer lookup, uniform over every sorted profile, including
the boundary vertices. Normalization to fractions only needs n > 0. -/
theorem all_profiles {D : Design} (hd : D ∈ designs) {i l j : ℕ}
    (hi : i ≤ l) (hl : l ≤ j) :
    let d := recipe D
    let r := selected d i l j
    d.localBounds ∧
    Encodes d r (multiple i l j * full * i) (multiple i l j * full * j)
      (multiple i l j * full * l) (numer D i l j) (multiple i l j * (i+l+j)) ∧
    (¬central i l j → r .lam = 0 ∧ r .eta = 0) ∧
    Valid (if central i l j then center D d else exterior D d) r := by
  have hv := verified hd
  obtain ⟨h₀,hm,hc,he⟩ := hv
  exact ⟨Recipe.localBounds_of_test h₀,realizes hm hi hl,off_center,passes hc he i l j⟩

end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.all_profiles
