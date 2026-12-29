import ClockSpectra.RadixGeneralCode

/-! Prefix actions, carry, and exact sections. -/
namespace ClockSpectra.RadixGeneral
open Profile
abbrev Act := Bits → Bits
def join (f g : Act) : Act := fun xs => g (f xs)
infixl:70 " ⋆ " => join
theorem assoc (f g h : Act) : f ⋆ (g ⋆ h) = f ⋆ g ⋆ h := rfl

def Node (f : Act) (r : Bool) (g : Bool → Act) : Prop :=
  f []=[] ∧ ∀ x xs, f (x::xs)=(x ^^ r)::g x xs

theorem Node.join {f g : Act} {r s : Bool} {l m : Bool → Act}
    (hf : Node f r l) (hg : Node g s m) :
    Node (f ⋆ g) (r ^^ s) (fun x => l x ⋆ m (x ^^ r)) := by
  constructor
  · simp [RadixGeneral.join,hf.1,hg.1]
  · intro x xs
    simp [RadixGeneral.join,hf.2,hg.2]

theorem Node.unique {f : Act} {r s : Bool} {l m : Bool → Act}
    (hf : Node f r l) (hg : Node f s m) : r=s ∧ l=m := by
  have hh (x xs) := List.cons.inj ((hf.2 x xs).symm.trans (hg.2 x xs))
  exact ⟨by simpa using (hh false []).1,funext fun x => funext fun xs => (hh x xs).2⟩

def bit (a : D) := decide (a.a%2=1)
def carry (x : Bool) (a : D) : D :=
  ⟨a.b,(a.a+(digit x).a-(digit (x ^^ bit a)).a)/2⟩

theorem recover (x : Bool) (a : D) :
    digit (x ^^ bit a) + pi*carry x a = digit x+a := by
  cases h : bit a <;> cases x <;> apply D.ext <;>
    simp [carry,h,digit] <;> simp [bit] at h <;> omega

theorem sum_carry (a : D) : pi*(carry false a+carry true a)=a+a := by
  cases h : bit a <;> apply D.ext <;>
    simp [carry,h,digit] <;> simp [bit] at h <;> omega

def T (a : D) : Act
  | [] => []
  | x::xs => (x ^^ bit a)::T (carry x a) xs

theorem nodeT (a : D) : Node (T a) (bit a) (fun x => T (carry x a)) :=
  ⟨rfl, fun _ _ => rfl⟩

@[simp] theorem T_length (a : D) (p : Bits) : (T a p).length=p.length := by
  induction p generalizing a with
  | nil => rfl
  | cons x p ih => rw [T,List.length_cons,ih,List.length_cons]

theorem T_code (a : D) (p : Bits) : Cong p.length (code (T a p)) (code p + a) := by
  induction p generalizing a with
  | nil => exact Cong.all _ _
  | cons x p ih =>
    rw [T,List.length_cons,code,code]
    apply ((Cong.refl _ _).add (ih (carry x a)).succ).trans
    rw [show digit (x ^^ bit a)+pi*(code p+carry x a) =
      digit (x ^^ bit a)+pi*carry x a+pi*code p by dsolve,recover,
      show digit x+a+pi*code p = digit x+pi*code p+a by dsolve]
    exact Cong.refl _ _

theorem prefix_inj {p q : Bits} (hl : q.length=p.length)
    (h : Cong p.length (code p) (code q)) : p=q := by
  induction p generalizing q with
  | nil => simp at hl;exact hl.symm
  | cons x p ih =>
    cases q with
    | nil => simp at hl
    | cons y q =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      obtain ⟨t,et⟩ := h
      rw [List.length_cons,power,code,code] at et
      have ea := congrArg D.a et
      have eb := congrArg D.b et
      simp [Int.mul_assoc] at ea eb
      have ex : x=y := by
        cases x <;> cases y <;> simp [digit] at ea ⊢ <;> omega
      subst y
      exact congrArg (List.cons x) (ih hl ⟨t, by apply D.ext <;> simp [Int.mul_assoc] <;> omega⟩)

theorem T_unique {a b : D} (h : T a=T b) : a=b := by
  apply Cong.eq
  intro n
  have ha := T_code a (List.replicate (n+1) true)
  have hb := T_code b (List.replicate (n+1) true)
  rw [h] at ha
  simp only [List.length_replicate,zeros] at ha hb
  rw [←show (0:D)+a=a by dsolve,←show (0:D)+b=b by dsolve]
  exact ha.symm.trans hb

theorem T_add (a b : D) : T a ⋆ T b = T (a+b) := by
  funext p
  have h := T_code b (T a p)
  rw [T_length] at h
  have he := (T_code a p).add (Cong.refl p.length b)
  rw [show code p+a+b=code p+(a+b) by dsolve] at he
  exact prefix_inj (by simp [join]) (by
    simp only [join,T_length];exact h.trans (he.trans (T_code _ _).symm))

theorem T_zero : T 0 = id := by
  funext p
  have he := T_code 0 p
  rw [show code p + 0 = code p by dsolve] at he
  exact prefix_inj (by simp) (by rw [T_length];exact he)

variable {P : Rules}

theorem apply_append (P : Rules) (v w : W) :
    applyW P (v++w) = applyW P v ⋆ applyW P w :=
  funext (append P v w)
theorem source (P : Rules) :
    Node (applyW P [0]) (parity (P 0)) (fun x => applyW P (stripe x (P 0))) :=
  ⟨rfl,leaf P 0⟩
theorem Shape.T_low (h : Shape P) (w : W) (hw : 0 ∉ w) :
    applyW P w = T (low w) := by
  funext p
  exact prefix_inj (by simp) (by rw [app_length]; exact (h.lower_word _ hw p).trans (T_code _ _).symm)

end ClockSpectra.RadixGeneral
