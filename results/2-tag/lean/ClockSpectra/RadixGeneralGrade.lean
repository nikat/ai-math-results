import ClockSpectra.RadixGeneralAct
import ClockSpectra.TraceWords

/-! Sums of displacements over all prefixes of fixed depth. -/
namespace ClockSpectra.RadixGeneral
open Profile

def scale (n : Nat) (d : D) := (⟨n,0⟩:D)*d

def Grade : Nat → Act → D → Prop
  | 0, f, d => f=T d
  | n+1, f, d => ∃ r g, ∃ a : Bool → D, Node f r g ∧ (∀ x, Grade n (g x) (a x)) ∧
      d=pi*(a false+a true)

variable {n : Nat} {f g : Act} {d e : D}

theorem Grade.unique (h : Grade n f d) (k : Grade n f e) : d=e := by
  induction n generalizing f d e with
  | zero => rw [Grade] at h k;exact T_unique (h.symm.trans k)
  | succ n ih =>
    obtain ⟨r,l,a,hl,ha,rfl⟩ := h
    obtain ⟨s,m,b,hm,hb,rfl⟩ := k
    obtain ⟨rfl,rfl⟩ := hl.unique hm
    rw [ih (ha false) (hb false),ih (ha true) (hb true)]

theorem Grade.add (h : Grade n f d) (k : Grade n g e) : Grade n (f ⋆ g) (d+e) := by
  induction n generalizing f g d e with
  | zero => rw [Grade] at *;rw [h,k,T_add]
  | succ n ih =>
    obtain ⟨r,l,a,hl,ha,rfl⟩ := h
    obtain ⟨s,m,b,hm,hb,rfl⟩ := k
    exact ⟨_,_,fun x => a x+b (x ^^ r),hl.join hm,
      fun x => ih (ha x) (hb (x ^^ r)), by cases r <;> dsolve⟩

theorem Grade.up (h : Grade n f d) : Grade (n+1) f (d+d) := by
  induction n generalizing f d with
  | zero =>
    rw [Grade] at h
    rw [h]
    exact ⟨_,_,fun x => carry x d,nodeT d,fun _ => rfl,(sum_carry d).symm⟩
  | succ n ih =>
    obtain ⟨r,l,a,hl,ha,rfl⟩ := h
    exact ⟨r,l,fun x => a x+a x,hl,fun x => ih (ha x),by dsolve⟩

theorem gradeT (d : D) (n : Nat) : Grade n (T d) (scale (2^n) d) := by
  induction n with
  | zero => rw [Grade,show scale (2^0) d=d by unfold scale;dsolve]
  | succ n ih =>
    rw [show scale (2^(n+1)) d = scale (2^n) d + scale (2^n) d by
          unfold scale;rw [Nat.pow_succ]; dsolve]
    exact ih.up

def mass (n : Nat) (d : D) (w : W) := scale (w.count 0) d + scale (2^n) (low w)
theorem mass_append (n : Nat) (d : D) (w v : W) :
    mass n d (w++v) = mass n d w + mass n d v := by
  unfold mass scale
  rw [List.count_append,low_append]
  dsolve

variable {P : Rules}
theorem grade_word (h : Shape P) (hf : Grade n (applyW P [0]) d) (w : W) :
    Grade n (applyW P w) (mass n d w) := by
  induction w with
  | nil =>
    rw [h.T_low [] (by simp),show mass n d []=scale (2^n) (low []) by
      unfold mass scale; rw [List.count_nil];dsolve]
    exact gradeT _ _
  | cons i w ih =>
    rw [show i::w=[i]++w from rfl,apply_append,mass_append]
    apply Grade.add _ ih
    have em (v : W) (hv : v.count 0=0) : mass n d v=scale (2^n) (low v) := by
      unfold mass scale
      rw [hv];dsolve
    match i with
    | 0 => rw [show mass n d [0]=d by unfold mass scale low;apply D.ext <;> simp]; exact hf
    | 1 | 2 =>
      rw [h.T_low _ (by decide),em _ (by decide)]
      exact gradeT _ _

theorem grade_balance (h : Shape P) (hf : Grade n (applyW P [0]) d) :
    d+d = pi*(d+d+scale (2^n) (low (P 0))) := by
  have e : Grade (n+1) (applyW P [0]) (pi*(mass n d (stripe false (P 0))+
      mass n d (stripe true (P 0)))) :=
    ⟨_,_,fun x => mass n d (stripe x (P 0)),source P,fun _ => grade_word h hf _,rfl⟩
  apply (hf.up.unique e).trans
  rw [←mass_append]
  have eq : low (stripe false (P 0)++stripe true (P 0)) = low (P 0) := by
    simp [low,List.count_append,Binary.count_stripe]
  rw [mass,eq,List.count_append,Binary.count_stripe,h.copies]
  unfold scale
  dsolve


theorem balance_length (t a b i j k : Int) (d : D) (ht : t ≠ 0)
    (h₁ : d+d = pi*(d+d+(⟨t,0⟩:D)*⟨a,b⟩))
    (h₂ : (⟨i,0⟩:D)*d + (⟨t,0⟩:D)*⟨j,k⟩ = 0) :
    2*(i+j+k) = (2+3*a+4*b)*i := by
  have u := congrArg D.a h₁
  have v := congrArg D.b h₁
  have p := congrArg D.a h₂
  have q := congrArg D.b h₂
  simp at u v p q
  have he : 2*(d.a+d.b) = -(t*(3*a+4*b)) := by grind
  have hi := congrArg (fun x => i*x) he
  have ht' : t*(2*(i+j+k) - (2+3*a+4*b)*i) = 0 := by grind
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp ht').resolve_left ht)

theorem grade_class (h : Shape P) (hf : Grade n (applyW P [0]) d) : HasClass P .I := by
  let m := 2+3*((P 0).count 1:Int)+4*((P 0).count 2:Int)
  have mult (j) (hj : TokenLength P zero j) : m ∣ 2*(j:Int) := by
    obtain ⟨w,rfl,hw⟩ := hj
    have e := grade_word h hf w
    rw [show applyW P w=T 0 by rw [T_zero]; exact funext (idWord hw)] at e
    have he := e.unique (gradeT 0 n)
    rw [show scale (2^n) 0=0 by unfold scale;dsolve] at he
    refine ⟨(w.count 0:Int),?_⟩
    rw [Trace.length_counts]
    simp only [Int.natCast_add]
    have : 0 < (2^n:Nat) := Nat.pow_pos (by decide)
    exact balance_length (↑(2^n : Nat)) _ _ _ _ _ d (by omega) (grade_balance h hf) he
  apply Binary.classI
  intro hp
  obtain ⟨j,hj,hk⟩ := (pulse_iff_consecutive P).mp hp
  have hd := Int.dvd_sub (mult _ hk) (mult _ hj)
  rw [show 2*((j+1:Nat):Int)-2*(j:Int) = 2 by omega] at hd
  have hle := Int.le_of_dvd (by decide : (0:Int)<2) hd
  have ht := Trace.length_counts (P 0)
  rw [h.copies] at ht
  have hp' := h.pos
  unfold m at hle
  omega

end ClockSpectra.RadixGeneral
