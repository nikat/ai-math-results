import ClockSpectra.GeneralSameGrade

/-! A signed displacement difference and its values on both children.
The parity of the total number of active sections is recorded modulo two.
These statistics obstruct a pulse when the central gap is even. -/
namespace ClockSpectra.Same

def sign (x : Bool) (i : Int) := if x then -i else i

def D (f : Act) (r : Bool) (n : Int) :=
  ∃ (a b : Act) (i j : Int), Sections f r a b ∧ Grade a i ∧ Grade b j ∧
    n = r.toNat + i - j

def Law (f : Act) (δ τ : Int) :=
  ∃ (r : Bool) (a b : Act) (k l m : Int) (s t : Bool),
    Sections f r a b ∧ D f r (k*δ) ∧ D a s (l*τ) ∧ D b t (m*τ) ∧ (k-l-m)%2 = 0

variable {f g a b : Act} {r s : Bool} {i j δ τ : Int}

theorem D.comp (hf : D f r i) (hg : D g s j) : D (f ⋆ g) (r ^^ s) (i+sign r j) := by
  obtain ⟨a,b,k,l,h,ha,hb,rfl⟩ := hf
  obtain ⟨c,d,m,n,h',hc,hd,rfl⟩ := hg
  have sec := h.join h'
  cases r <;> simp only [pick,sign,Bool.false_eq_true,ite_true,ite_false,Bool.not_true,
    Bool.not_false] at sec ⊢
  · exact ⟨_,_,_,_,sec,ha.comp hc,hb.comp hd,by cases s <;> simp <;> omega⟩
  · exact ⟨_,_,_,_,sec,ha.comp hd,hb.comp hc,by cases s <;> simp <;> omega⟩

theorem D.translated {m : Mask} (hf : D f r i) (hm : XorMode f m) :
    i = ((m 0).toNat : Int) := by
  obtain ⟨a,b,k,l,h,ha,hb,rfl⟩ := hf
  obtain ⟨rfl,h₁,h₂⟩ := h.xorMode hm
  rw [(ha.translation h₁).1,(hb.translation h₂).1]
  omega

theorem D.reindex (hf : D f r i) (h : i = j) : D f r j := h ▸ hf

theorem D.unit (i : Int) : D (T i) (digit i) 0 := by
  refine ⟨_,_,_,_,T_sections i,.unit _,.unit _,?_⟩
  by_cases hi : i%2 = 1 <;> simp [digit,hi] <;> omega

theorem Law.unit (δ τ i : Int) : Law (T i) δ τ := by
  refine ⟨_,_,_,0,0,0,digit (i/2),digit ((i+1)/2),T_sections i,?_,?_,?_,rfl⟩ <;>
    rw [Int.zero_mul] <;> exact D.unit _

private theorem D.sum {i j x : Int} (hf : D f r (i*x)) (hg : D g s (j*x)) :
    D (f ⋆ g) (r ^^ s) ((i+sign r j)*x) :=
  (hf.comp hg).reindex (by cases r <;> simp [sign] <;> grind)

theorem Law.comp (hf : Law f δ τ) (hg : Law g δ τ) : Law (f ⋆ g) δ τ := by
  obtain ⟨r,a,b,k,l,m,s,t,h,hd,ha,hb,he⟩ := hf
  obtain ⟨r',a',b',k',l',m',s',t',h',hd',ha',hb',he'⟩ := hg
  have sec := h.join h'
  have sum := hd.sum hd'
  cases r <;> simp only [pick,Bool.false_eq_true,ite_true,ite_false,Bool.not_true,
    Bool.not_false] at sec
  · refine ⟨_,_,_,_,_,_,_,_,sec,sum,ha.sum ha',hb.sum hb',?_⟩
    cases s <;> cases t <;> simp [sign] <;> omega
  · refine ⟨_,_,_,_,_,_,_,_,sec,sum,ha.sum hb',hb.sum ha',?_⟩
    cases s <;> cases t <;> simp [sign] <;> omega

private theorem unit_factors (x y : Int) (he : x*y = 1) : x.natAbs = 1 ∧ y.natAbs = 1 := by
  have hu := congrArg Int.natAbs he
  rw [Int.natAbs_mul] at hu
  have h : x.natAbs * y.natAbs = 1 := hu
  have he₁ := Nat.eq_one_of_mul_eq_one_right h
  have he₂ := Nat.eq_one_of_mul_eq_one_left h
  omega

theorem Law.bits {m : Mask} (hf : Law f δ τ) (ht : XorMode f m)
    (he : τ%2 = 0) :
    m 1 = false ∧ (m 0 = true → δ.natAbs = 1 ∧ τ = 0) := by
  obtain ⟨r,a,b,k,l,n,s,t,h,hd,ha,hb,hh⟩ := hf
  obtain ⟨_,ha',hb'⟩ := h.xorMode ht
  have h0 := hd.translated ht
  have h1 : l*τ = ((m 1).toNat : Int) := ha.translated ha'
  have h2 : n*τ = ((m 1).toNat : Int) := hb.translated hb'
  have hz : m 1 = false := by
    cases hy : m 1
    · rfl
    · rw [hy] at h1
      have := (unit_factors _ _ h1).2
      omega
  refine ⟨hz,fun h₀ => ?_⟩
  rw [h₀] at h0
  obtain ⟨hk,hδ⟩ := unit_factors _ _ h0
  refine ⟨hδ,?_⟩
  apply Classical.byContradiction
  intro hn
  rw [hz] at h1 h2
  have hl := (Int.mul_eq_zero.mp h1).resolve_right hn
  have hm := (Int.mul_eq_zero.mp h2).resolve_right hn
  omega

end ClockSpectra.Same
