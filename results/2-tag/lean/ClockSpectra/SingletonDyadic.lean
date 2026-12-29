import ClockSpectra.SingletonOpposite

/-! Iterating the active stripe with positive words halves the signed
central gap. At the first odd gap the resulting word is an ordinary
negative shift. This also proves physical boundedness. -/
namespace ClockSpectra.Singleton
open Same Opposite
variable {α : Type} {P : Table α} {X B C : α} {k : Nat} {b : Shape} {w : List α}

def core (P : Table α) (C : α) (w : List α) (m : Nat) := w ++ shifts P C m ++ w
def wrap (P : Table α) (C : α) (w : List α) (i j : Nat) :=
  shifts P C i ++ w ++ shifts P C j

def Twin (P : Table α) (C : α) (w : List α) (b : Shape) :=
  ∀ x : Bool, sweep P (true ^^ x) w = if x = b.z then
    wrap P C (core P C w b.m) b.l b.u else shifts P C b.v

def Rigid (P : Table α) (C : α) (w : List α) (N : Nat) :=
  parity w = digit N ∧ ∀ x : Bool, ∃ i j : Nat, i+j=(x.toNat+N)/2 ∧
    sweep P (true ^^ x) w = wrap P C w i j

private theorem equal_T {p q : Mask} {n : Nat} (h : ∀ i, i ≤ n → p i = q i)
    (j : Int) : T j p n = T j q n := by
  induction n generalizing p q j with
  | zero => rw [T,T,h 0 (by omega)]
  | succ n ih =>
    have eq : ∀ i, i ≤ n → shift p i = shift q i := fun i hi => h (i+1) (by omega)
    rw [T,T,h 0 (by omega)]
    exact ih eq _

theorem Rigid.shift {N : Nat} (hw : Rigid P C w N) (h : Base P X B C k) :
    op P true w = T (-(N : Int)) := by
  have hd : parity w = digit (-(N : Int)) := by
    rw [hw.1]
    simp [digit]
  funext p n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    obtain ⟨x,p,rfl⟩ : ∃ x v, p = prepend x v := by
      refine ⟨p 0,ClockSpectra.shift p,?_⟩; funext j; cases j <;> rfl
    obtain ⟨i,j,hij,he⟩ := hw.2 x
    have eq : carry (-(N:Int)) x = (i:Int)+(-(N:Int))+j := by unfold carry;omega
    rw [op_step,he,wrap,op_append,op_append,h.Ts,h.Ts,hd,T_step,eq,← T_add,← T_add]
    cases n with
    | zero => rfl
    | succ j' => exact equal_T (fun i' hi => ih i' (by omega) (T i p)) (j:Int)

theorem Rigid.bounded {N : Nat} (hw : Rigid P C w N) (h : Base P X B C k) :
    Bounded P w := by
  have paths (xs : List Bool) (i j : Nat) (hij : i+j ≤ 2*(N+2)) :
      ∃ I J, I+J ≤ 2*(N+2) ∧ run P (wrap P C w i j) xs = wrap P C w I J := by
    induction xs generalizing i j with
    | nil => exact ⟨i,j,hij,rfl⟩
    | cons v xs ih =>
      obtain ⟨x,rfl⟩ : ∃ x, v = (true ^^ x) := ⟨true ^^ v,by simp⟩
      let y := x ^^ parity (shifts P C i)
      obtain ⟨l,u,hlu,he⟩ := hw.2 y
      let z := y ^^ parity w
      have yz : y.toNat ≤ 1 := by cases y <;> decide
      have xz : x.toNat ≤ 1 := by cases x <;> decide
      have zz : z.toNat ≤ 1 := by cases z <;> decide
      have hh : ((x.toNat+i)/2+l)+(u+(z.toNat+j)/2) ≤ 2*(N+2) := by omega
      obtain ⟨I,J,hIJ,eq⟩ := ih _ _ hh
      refine ⟨I,J,hIJ,?_⟩
      rw [run]
      refine Eq.trans ?_ eq
      rw [wrap,sweep_append,sweep_append,h.shift_step,parity_append,
          Bool.xor_assoc,he,Bool.xor_assoc true x,← Bool.xor_assoc x (parity (shifts P C i))
          (parity w),h.shift_step]
      simp only [wrap,shifts_add,List.append_assoc,y,z]
  have len (i : Nat) : (shifts P C i).length = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [shifts_succ,List.length_append,ih,h.copy]; simp;omega
  refine ⟨2*(N+2)+w.length,fun xs => ?_⟩
  obtain ⟨i,j,hij,he⟩ := paths xs 0 0 (by omega)
  rw [show wrap P C w 0 0 = w by simp [wrap,shifts]] at he
  rw [he,wrap,List.length_append,List.length_append,len,len]
  omega


def next (b : Shape) (r : Bool) : Shape :=
  let t := b.z ^^ r
  ⟨b.z,b.l,b.u + (t.toNat+b.m)/2 + b.l,b.u,b.v+((!t).toNat+b.m)/2+b.v⟩

theorem next_d (b : Shape) (r : Bool) (he : digit (b.d r) = false) :
    b.d r = 2*(next b r).d r := by
  simp only [next,Shape.d,Shape.A,Shape.B,digit] at he ⊢
  cases hz : b.z <;> cases r <;> simp [hz] at he <;> simp <;> omega

theorem next_size (b : Shape) (r : Bool) : b.m + (next b r).size = 2*b.size := by
  unfold Shape.size next
  cases b.z ^^ r <;> simp <;> omega

theorem Base.core_parity (h : Base P X B C k) (w : List α) (m : Nat) :
    parity (core P C w m) = digit m := by
  rw [core,parity_append,parity_append,h.shift_parity]
  have he : digit m = decide (m%2=1) := by simp [digit];omega
  rw [he]
  cases parity w <;> cases decide (m%2=1) <;> rfl

theorem Twin.step (hw : Twin P C w b) (h : Base P X B C k) (x : Bool) :
    sweep P (true ^^ x) (core P C w b.m) =
    (if x = b.z then wrap P C (core P C w b.m) b.l b.u else shifts P C b.v) ++
    shifts P C (((x ^^ parity w).toNat+b.m)/2) ++
    (if (x ^^ digit (b.d (parity w))) = b.z then wrap P C (core P C w b.m) b.l b.u
      else shifts P C b.v) := by
  have he : parity (shifts P C b.m) = digit b.m := by rw [h.shift_parity];simp [digit];omega
  have he' : (parity w ^^ parity (shifts P C b.m)) = digit (b.d (parity w)) := by
    rw [he,b.gap_parity,Bool.xor_comm]
  conv => lhs; rw [core,sweep_append,sweep_append,parity_append,he',
    Bool.xor_assoc true x,Bool.xor_assoc true x,hw,hw,h.shift_step]

theorem Twin.next (hw : Twin P C w b) (h : Base P X B C k)
    (he : digit (b.d (parity w)) = false) :
    Twin P C (core P C w b.m) (Singleton.next b (parity w)) := by
  intro x
  rw [hw.step h,he,Bool.xor_false]
  by_cases hx : x = b.z
  · subst x
    simp only [Singleton.next,ite_true,wrap]
    change _ = _ ++ (_ ++ _ ++ _) ++ _
    simp only [shifts_add,List.append_assoc]
  · have hx' : x = !b.z := (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ hx
    simp only [Singleton.next,hx,ite_false,shifts_add]
    rw [show (x ^^ parity w) = !(b.z ^^ parity w) by simp [hx']]

def J (b : Shape) := b.m + 2*(b.l+b.u+b.v)

theorem Twin.last (hw : Twin P C w b) (h : Base P X B C k)
    (he : digit (b.d (parity w)) = true) :
    Rigid P C (core P C w b.m) (J b) := by
  constructor
  · rw [h.core_parity]
    simp [J,digit]
  intro x
  rw [hw.step h,he]
  have r : parity w = !(digit b.m) := by
    rw [b.gap_parity] at he
    exact (by decide : ∀ a b : Bool, (a ^^ b) = true → b = !a) _ _ he
  have size : b.l+b.u+b.v+(((x ^^ parity w).toNat+b.m)/2) = (x.toNat+J b)/2 := by
    rw [r]
    unfold J digit
    cases x <;> by_cases hp : (b.m:Int)%2=1 <;> simp [hp] <;> omega
  let t := ((x ^^ parity w).toNat+b.m)/2
  by_cases hx : x = b.z
  · refine ⟨b.l,b.u+t+b.v,by unfold t;omega,?_⟩
    simp [hx,wrap,shifts_add,t]
  · have hx' : (x ^^ true) = b.z := (by decide : ∀ x y : Bool, x ≠ y → (x ^^ true) = y) _ _ hx
    refine ⟨b.v+t+b.l,b.u,by unfold t;omega,?_⟩
    simp only [hx,hx',ite_false,ite_true,wrap,shifts_add,List.append_assoc,t]


def Negative (P : Table α) (D : Nat) : Prop :=
  ∃ q n j : Nat, ∃ v : List α, 0 < j ∧ n+j = 2^q*D ∧
    Built P n v ∧ Bounded P v ∧ op P true v = T (-(j:Int))

theorem Twin.negative (hw : Twin P C w b) (h : Base P X B C k) {n : Nat}
    (hu : Built P n w) (hl : 0 < b.size) (hd : b.d (parity w) ≠ 0) :
    Negative P (n + b.size) := by
  suffices ∀ t, (b.d (parity w)).natAbs ≤ t → Negative P (n+b.size) from
    this _ (Nat.le_refl _)
  intro t
  induction t generalizing n b w with
  | zero => intro;omega
  | succ t ih =>
    intro ht
    have hc : Built P (n+b.m+n) (core P C w b.m) :=
      (hu.mul (built_shifts _ _ _)).mul hu
    cases he : digit (b.d (parity w)) with
    | true =>
      have last := hw.last h he
      refine ⟨1,_,J b,_,?_,?_,hc,last.bounded h,last.shift h⟩ <;> unfold Shape.size at hl <;>
        simp [J,Shape.size] <;> omega
    | false =>
      have hpar : parity (core P C w b.m) = parity w := by
        rw [h.core_parity]
        rw [b.gap_parity] at he
        exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ he
      have hy := next_d _ _ he
      have hs := next_size b (parity w)
      have hpos : 0 < (Singleton.next b (parity w)).size := by
        have : b.m ≤ b.size := by unfold Shape.size;omega
        omega
      obtain ⟨q,a,j,v,hj,hlen,hv,hb,ha⟩ := ih (hw.next h he) hc hpos
        (by rw [hpar];omega) (by rw [hpar];omega)
      refine ⟨q+1,a,j,v,hj,?_,hv,hb,ha⟩
      rw [Nat.pow_succ,Nat.mul_assoc,← show n+b.m+n+(Singleton.next b (parity w)).size = 2*(n+b.size)
        by omega]
      exact hlen

theorem Base.dyadic (h : Base P X B C k) {M : Nat}
    (hg : Nat.gcd (M+1) (k-1) = 1) (he : k%2 = 0)
    (hn : Negative P (1+M)) : nonzero P := by
  apply (nonzero_iff_gcd_one P).mpr
  refine ⟨fun _ _ => Nat.one_dvd _,fun d hd => ?_⟩
  obtain ⟨q,n,j,v,hj,hlen,hv,hb,ha⟩ := hn
  have gap := h.gap hv hb hj ha hd
  have len := hd _ (build_id (hv.mul (built_shifts P C j))
    (bounded_append.mpr ⟨hb,h.boundedS _⟩) (by
      rw [op_append,ha,h.Ts,T_add,show -(j:Int)+j=0 by omega,T_zero]))
  rw [hlen] at len
  have ho : Nat.gcd 2 (k-1) = 1 := by
    rw [Nat.gcd_rec]
    rw [show (k-1)%2=1 by have := h.pos;omega]
    decide
  have p : Nat.Coprime (2^q) (k-1) := (show Nat.Coprime 2 (k-1) from ho).pow_left q
  have gcd := Nat.dvd_gcd len gap
  rw [Nat.mul_comm,Nat.add_comm 1 M,Nat.gcd_mul_left_left_of_gcd_eq_one p,hg] at gcd
  exact gcd

end ClockSpectra.Singleton
