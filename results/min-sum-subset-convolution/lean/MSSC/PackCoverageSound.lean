import MSSC.PackCoverageLetter

/-! Soundness is local. Both weights and the pointwise sum equation
are preserved by concatenation, then by the inverse slot order. -/
namespace MSSC.Edition2.Dense.Pattern.Coverage
open Block Masks MSSC.Edition2.Suffix Combinations

structure ValidMasks (n i j x y z : Nat) : Prop where
  first : x < 2^n
  second : y < 2^n
  output : z < 2^n
  left : ones n x = i
  right : ones n y = j
  total : Union n x y z

namespace ValidMasks
variable {n i j x y z m a b u v w : Nat}

theorem apart (h : ValidMasks n i j x y z) : Apart n x y := by
  intro k hk
  rw [h.total k hk]
  have := binary z k
  omega

theorem xor_eq (h : ValidMasks n i j x y z) : x ^^^ y = z :=
  union_xor h.total h.first h.second h.output

theorem weight (h : ValidMasks n i j x y z) : ones n z = i+j := by
  rw [← Masks.union_count h.total,h.left,h.right]

theorem push (p : Order n) (h : ValidMasks n i j x y z) :
    ValidMasks n i j (p.push x) (p.push y) (p.push z) :=
  ⟨p.push_lt _,p.push_lt _,p.push_lt _,(p.push_count x).trans h.left,
    (p.push_count y).trans h.right,p.push_union.mpr h.total⟩

private theorem upper (hx : x < 2^n) (u k : Nat) :
    cell (x+2^n*u) (n+k) = cell u k := by
  rw [cell,Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx,Nat.zero_add]
  rfl

theorem append (h : ValidMasks n i j x y z) (g : ValidMasks m a b u v w) :
    ValidMasks (n+m) (i+a) (j+b) (x+2^n*u) (y+2^n*v) (z+2^n*w) := by
  refine ⟨combine_lt h.first g.first,combine_lt h.second g.second,combine_lt h.output g.output,
    ?_,?_,?_⟩
  · rw [combine_count h.first,h.left,g.left]
  · rw [combine_count h.second,h.right,g.right]
  · intro k hk
    by_cases e : k < n
    · rw [low _ _ e,low _ _ e,low _ _ e]
      exact h.total k e
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [upper h.first,upper h.second,upper h.output]
    exact g.total l (Nat.lt_of_add_lt_add_left hk)

theorem ofCell (c : Cell n i j) : ValidMasks n i j c.I c.J (c.I ^^^ c.J) :=
  ⟨c.wI,c.wJ,Nat.xor_lt_two_pow c.wI c.wJ,c.aI,c.aJ,c.empty.sum⟩

theorem complement (hx : x < 2^n) (wt : ones n x = i) :
    ValidMasks n i (n-i) x (flip n x) (2^n-1) := by
  refine ⟨hx,flip_lt hx,by have := Nat.two_pow_pos n; omega,wt,?_,?_⟩
  · have := flip_ones x n
    omega
  · intro k hk
    have a := flip_bit x hk
    have b := flip_bit 0 hk
    simp only [Suffix.flip,Nat.zero_xor,cell,Nat.zero_div,Nat.zero_mod,Nat.add_zero] at b
    rw [Nat.add_comm,a]
    exact b.symm

theorem frozen (n : Nat) : ValidMasks n n 0 (2^n-1) 0 (2^n-1) := by
  have zero : ones n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [ones_succ,ih,cell,Nat.zero_div,Nat.zero_mod]
  have h := flip_ones 0 n
  rw [zero,Nat.add_zero,Suffix.flip,Nat.zero_xor] at h
  have small : 2^n-1 < 2^n := by have := Nat.two_pow_pos n; omega
  exact ⟨small,Nat.two_pow_pos _,small,h,zero,fun _ _ => by simp [cell]⟩

end ValidMasks

variable {m d r n : Nat} {p : Sheet m d r}

theorem valid_letter (f : p.Format) (zero : p.shift (Mask.zeroAddr _) = 0)
    (c : Fin p.cells) (u : Fin p.cuts) :
    ValidMasks (m+d) p.L.x p.L.y (letterA p c u) (letterB p c u) (letterT p c) := by
  have w : ones d (p.U u) = p.L.x-p.L.need := unrank_ones u.isLt
  have b : p.U u < 2^d := unrank_lt u.isLt
  have h := ((ValidMasks.ofCell (p.cell c)).append (ValidMasks.complement b w)).push
    (p.order (p.split c))
  rw [Nat.add_sub_of_le f.front,← f.right] at h
  rw [letterA_eq f zero,letterB_eq f]
  exact h

theorem valid_letters (f : p.Format) (zero : p.shift (Mask.zeroAddr _) = 0)
    (c : p.Tests n) (u : p.Cuts n) :
    ValidMasks ((m+d)*n) (n*p.L.x) (n*p.L.y)
      (p.maskX (p.source 0 c u)) (p.maskY (p.partner c u)) (p.maskZ c) := by
  induction n with
  | zero =>
    simp only [Sheet.maskX,Sheet.maskY,Sheet.maskZ,binary_empty,Nat.mul_zero,Nat.zero_mul]
    exact ValidMasks.frozen 0
  | succ n ih =>
    rw [x_step,y_step,z_step,Nat.mul_succ,Nat.succ_mul,Nat.succ_mul,
      Nat.add_comm _ (m+d),Nat.add_comm _ p.L.x,Nat.add_comm _ p.L.y]
    exact (valid_letter f zero _ _).append (ih _ _)

theorem valid_pattern (f : p.Format) (zero : p.shift (Mask.zeroAddr _) = 0)
    (v : Pattern p) (c : v.Place) (u : v.Part) :
    ValidMasks v.n (v.z.i+(v.X+(v.f+v.b*p.L.x))) (v.z.j+(v.Y+(0+v.b*p.L.y)))
      (v.A c u) (v.B c u) (v.T c) := by
  have h := v.fits c u
  obtain ⟨sum,g⟩ := v.partition c u
  have ordinary : ValidMasks v.D v.X v.Y (v.U c u) (v.V c u) (v.unionMask c) :=
    ⟨h.1,g.1,v.union_lt c,h.2.2,g.2.2,sum⟩
  have letters := valid_letters f zero (v.blocks c) (v.localCuts u)
  exact ((ValidMasks.ofCell (v.front c)).append
    (ordinary.append ((ValidMasks.frozen v.f).append letters))).push v.perm

variable {D : Design} (s : Profile.Sample D)

theorem valid (slots : List Nat) (ok : (List.range s.n).Perm slots) (t : Nat)
    (c : (s.pattern slots ok t).Place) (u : (s.pattern slots ok t).Part) :
    let v := s.pattern slots ok t
    ValidMasks s.n s.i s.j (v.A c u) (v.B c u) (v.T c) := by
  let v := s.pattern slots ok t
  have q := valid_pattern s.format (shift_origin s) v c u
  have x : s.sheet.L.x = s.h1 := by
    change s.front.count 0 + s.back.count 0 = _
    rw [Profile.Sample.front,Profile.Sample.back,Rows.form_zero,Rows.form_zero,
      Profile.Sample.h1,Profile.Recipe.h1,Nat.mul_add]
    rfl
  have y : s.sheet.L.y = s.h2 := by
    change s.front.count 1 + s.back.count 1 = _
    rw [Profile.Sample.front,Profile.Sample.back,Rows.form_one,Rows.form_one,
      Profile.Sample.h2,Profile.Recipe.h2,Nat.mul_add]
    rfl
  have i : v.z.i+(v.X+(v.f+v.b*s.sheet.L.x)) = s.i := by
    change s.I+(s.X+(s.free+s.b*s.sheet.L.x)) = s.i
    rw [x,← s.sizes.1]
    omega
  have j : v.z.j+(v.Y+(0+v.b*s.sheet.L.y)) = s.j := by
    change s.J+(s.Y+(0+s.b*s.sheet.L.y)) = s.j
    rw [y,← s.sizes.2.1]
    omega
  have len : v.n = s.n := s.pattern_length slots ok t
  rwa [i,j,len] at q

theorem sound (slots : List Nat) (ok : (List.range s.n).Perm slots) (t : Nat)
    (c : (s.pattern slots ok t).Place) (u : (s.pattern slots ok t).Part) :
    let v := s.pattern slots ok t
    ones s.n (v.A c u) = s.i ∧ ones s.n (v.B c u) = s.j ∧
      Union s.n (v.A c u) (v.B c u) (v.T c) := by
  have h := valid s slots ok t c u
  exact ⟨h.left,h.right,h.total⟩

end MSSC.Edition2.Dense.Pattern.Coverage
