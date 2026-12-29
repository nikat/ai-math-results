import ClockSpectra.RadixGeneralSlope
import ClockSpectra.TraceWords

/-! The opposite-stripe case. -/
namespace ClockSpectra.RadixGeneral
open Profile
variable {P : Rules} {A B C : D}

theorem class_of_trans (h : Shape P) (f : Affine P 1 1 C) (hc : C.a+C.b<0) :
    HasClass P .I := by
  have mult (j) (hj : TokenLength P zero j) : 1-C.a-C.b ∣ (j:Int) := by
    obtain ⟨w,rfl,hw⟩ := hj
    have he : 0 = move C w := by
      apply Cong.eq
      intro n
      have ht := trans_word h f w (List.replicate (n+1) true)
      rw [idWord hw,zeros,List.length_replicate,show (0:D)+move C w=move C w by dsolve] at ht
      exact ht
    have hu := congrArg D.a he
    have hv := congrArg D.b he
    simp [move] at hu hv
    refine ⟨(w.count 0:Int),?_⟩
    rw [Trace.length_counts]
    simp only [Int.natCast_add]
    grind
  apply Binary.classI
  intro hp
  obtain ⟨n,hn,hm⟩ := (pulse_iff_consecutive P).mp hp
  have he := Int.dvd_sub (mult _ hm) (mult _ hn)
  rw [show ((n+1:Nat):Int)-(n:Int) = 1 by omega] at he
  have := Int.le_of_dvd (by decide : (0:Int)<1) he
  omega

theorem split_one (w : W) (hw : w.count 0 = 1) :
    ∃ l u : W, w=l++[0]++u ∧ 0 ∉ l ∧ 0 ∉ u := by
  obtain ⟨l,u,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0<w.count 0 by omega))
  simp [List.count_append] at hw
  refine ⟨l,u,by simp,?_,?_⟩ <;> intro hh <;> have := List.count_pos_iff.mpr hh <;> omega

theorem sandwich (h : Shape P) {l u : W} (hl : 0 ∉ l) (hu : 0 ∉ u)
    (p : Bits) (f : ∀ q : Bits, q.length=p.length →
      Cong p.length (A * code (applyW P [0] q)) (B * code q+C)) :
    Cong p.length (A * code (applyW P (l++[0]++u) p))
      (B*code p+C+(B*low l+A*low u)) := by
  rw [append,append]
  have h₁ := (h.lower_word l hl p).mul B
  have h₂ := f (applyW P l p) (by simp)
  have h₃ := (h.lower_word u hu (applyW P [0] (applyW P l p))).mul A
  simp only [app_length] at h₃
  rw [show A*(code (applyW P [0] (applyW P l p))+low u)=
    A*code (applyW P [0] (applyW P l p))+A*low u by dsolve] at h₃
  rw [show B*code p+C+(B*low l+A*low u) = B*(code p+low l)+C+A*low u by dsolve]
  exact h₃.trans ((h₂.trans (h₁.add (Cong.refl _ _))).add (Cong.refl _ _))

def shift (r : Bool) (A B l u : D) : D :=
  -((pi+1)*(A*digit (true ^^ r)+pi*(B*l+A*u)))
def sign (r : Bool) : D := digit (false ^^ r) - digit (true ^^ r)

theorem split_affine (h : Shape P) {l u j v : W}
    (hl : 0 ∉ l) (hu : 0 ∉ u) (hj : 0 ∉ j) (hv : 0 ∉ v)
    (h₀ : stripe true (P 0)=l++[0]++u) (h₁ : stripe false (P 0)=j++[0]++v)
    (he : B - A*sign (parity (P 0)) =
      pi*(B*(low j-low l)+A*(low v-low u))) :
    Affine P A B (shift (parity (P 0)) A B (low l) (low u)) := by
  let C := shift (parity (P 0)) A B (low l) (low u)
  have t (n : Nat) (p : Bits) (hp : p.length=n) :
      Cong n (A*code (applyW P [0] p)) (B*code p+C) := by
    induction n generalizing p with
    | zero => exact Cong.all _ _
    | succ n ih =>
      cases p with
      | nil => contradiction
      | cons x p =>
        simp only [List.length_cons,Nat.succ.injEq] at hp
        subst n
        rw [leaf,code,code]
        have e (x : Bool) (j' v' : W) (ee : stripe x (P 0)=j'++[0]++v')
            (ej : 0 ∉ j') (ev : 0 ∉ v') :
            Cong (p.length+1) (A*(digit (x ^^ parity (P 0)) +
              pi*code (applyW P (stripe x (P 0)) p)))
              (A*digit (x ^^ parity (P 0)) + pi*(B*code p+C+(B*low j'+A*low v'))) := by
          rw [ee,show A*(digit (x ^^ parity (P 0)) + pi*code (applyW P (j'++[0]++v') p))=
            A*digit (x ^^ parity (P 0))+pi*(A*code (applyW P (j'++[0]++v') p)) by dsolve]
          exact (Cong.refl _ _).add (sandwich h ej ev p ih).succ
        cases x
        · apply (e false j v h₁ hj hv).trans
          rw [show B*(digit false+pi*code p)+C=A*digit (false ^^ parity (P 0)) +
              pi*(B*code p+C+(B*low j+A*low v)) by
                calc
                  _ = A*digit (false ^^ parity (P 0)) +
                      pi*(B*code p+C+(B*low j+A*low v)) +
                      (B-A*sign (parity (P 0)) - pi*(B*(low j-low l)+A*(low v-low u))) := by
                        unfold C shift sign
                        rw [digit]
                        dsolve
                  _ = _ := by rw [he]; dsolve]
          exact Cong.refl _ _
        · apply (e true l u h₀ hl hu).trans
          rw [show B*(digit true+pi*code p)+C=A*digit (true ^^ parity (P 0)) +
              pi*(B*code p+C+(B*low l+A*low u)) by unfold C shift; rw [digit];dsolve]
          exact Cong.refl _ _
  exact fun p => t p.length p rfl


theorem split_class (h : Shape P) (ht : (stripe true (P 0)).count 0=1) :
    HasClass P .I := by
  have hf := Binary.count_stripe 0 (P 0)
  rw [h.copies,ht] at hf
  obtain ⟨l,u,h₀,hl,hu⟩ := split_one _ ht
  obtain ⟨j,v,h₁,hj,hv⟩ := split_one _ (show (stripe false (P 0)).count 0=1 by omega)
  let r := parity (P 0)
  let A := 1+pi*(low l-low j)
  let B := sign r + pi*(low v-low u)
  have ha : odd A := by simp [odd,A]
  have hb : odd B := by unfold B;cases r <;> simp [odd,sign,digit] <;> omega
  have eq : B - A*sign (parity (P 0)) = pi*(B*(low j-low l)+A*(low v-low u)) := by
    unfold B A r
    dsolve
  have f := split_affine h hl hu hj hv h₀ h₁ eq
  have ls (w : W) (hw : 0 ∉ w) : w.length = w.count 1 + w.count 2 := by
    rw [Trace.length_counts,List.count_eq_zero_of_not_mem hw,Nat.zero_add]
  have he := stripe_lengths (P 0)
  simp only [h₀,h₁,List.length_append,List.length_singleton,ls l hl,ls u hu,ls j hj,ls v hv] at he
  have hpos := h.pos
  apply Binary.classI
  intro hp
  rcases slope h f ha hb hp with ep|ep
  · have eq' : (1:D) - 1*sign (parity (P 0)) =
          pi*(1*(low j-low l)+1*(low v-low u)) := by
      calc
        _ = pi*(1*(low j-low l)+1*(low v-low u)) + (A-B) := by unfold A B r;dsolve
        _ = _ := by rw [ep];dsolve
    have fp := split_affine h hl hu hj hv h₀ h₁ eq'
    have hc : (shift r 1 1 (low l) (low u)).a+(shift r 1 1 (low l) (low u)).b < 0 := by
      unfold r
      cases er : parity (P 0) <;> simp [shift,digit,low] <;> simp [parity] at er <;> omega
    exact (by decide : true ≠ false) ((class_of_trans h fp hc pulse).mp hp 0)
  · have ea := congrArg D.a ep
    have eb := congrArg D.b ep
    unfold A B r at ea eb
    cases er : parity (P 0) <;> simp [er,low,sign,digit] at ea eb <;>
      simp [parity] at er <;> omega

end ClockSpectra.RadixGeneral
