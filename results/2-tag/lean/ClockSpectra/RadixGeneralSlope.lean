import ClockSpectra.RadixGeneralCode

/-! A prefix-affine action cannot have a nontrivial odd-order slope. -/
namespace ClockSpectra.RadixGeneral
open Profile
variable {P : Rules} {A B C : D}

def Affine (P : Rules) (A B C : D) :=
  ∀ p, Cong p.length (A * code (applyW P [0] p)) (B * code p + C)

def gap (p q : Bits) := code p - code q

theorem single (h : Shape P) (f : Affine P A B C) (p q : Bits) (hp : p.length=q.length)
    (i : Fin 3) :
    Cong p.length (power A ([i].count 0) * gap (applyW P [i] p) (applyW P [i] q))
      (power B ([i].count 0) * gap p q) := by
  unfold gap
  match i with
  | 0 =>
    have he := f q
    rw [←hp] at he
    have eq := (f p).sub he
    change Cong p.length (A * 1 * _) (B * 1 * _)
    rwa [show A*1*(code (applyW P [0] p)-code (applyW P [0] q)) =
             A*code (applyW P [0] p)-A*code (applyW P [0] q) by dsolve,
         show B*1*(code p-code q) = B*code p+C-(B*code q+C) by dsolve]
  | 1 =>
    have he := (h.lower q).1
    rw [←hp] at he
    have eq := (h.lower p).1.sub he
    change Cong p.length (1 * _) (1 * _)
    rwa [show 1*(code (applyW P [1] p)-code (applyW P [1] q)) =
             code (applyW P [1] p)-code (applyW P [1] q) by dsolve,
         show 1*(code p-code q) = code p+1-(code q+1) by dsolve]
  | 2 =>
    have he := (h.lower q).2
    rw [←hp] at he
    have eq := (h.lower p).2.sub he
    change Cong p.length (1 * _) (1 * _)
    rwa [show 1*(code (applyW P [2] p)-code (applyW P [2] q)) =
             code (applyW P [2] p)-code (applyW P [2] q) by dsolve,
         show 1*(code p-code q) = code p+pi-(code q+pi) by dsolve]

theorem compose {a b c d x y z : D} {n : Nat}
    (u : Cong n (a*y) (b*x)) (v : Cong n (c*z) (d*y)) :
    Cong n (a*c*z) (b*d*x) := by
  have h := v.mul a
  rw [show a*(d*y)=d*(a*y) by dsolve] at h
  rw [show a*c*z=a*(c*z) by dsolve,show b*d*x=d*(b*x) by dsolve]
  exact h.trans (u.mul _)

theorem affine_word (h : Shape P) (f : Affine P A B C) (w : W) (p q : Bits)
    (hp : p.length=q.length) :
    Cong p.length (power A (w.count 0) * gap (applyW P w p) (applyW P w q))
      (power B (w.count 0) * gap p q) := by
  induction w generalizing p q with
  | nil => rw [nil,nil,List.count_nil,power,power];exact Cong.refl _ _
  | cons i w ih =>
    have e := ih (applyW P [i] p) (applyW P [i] q) (by simp [hp])
    rw [app_length] at e
    rw [show i::w=[i]++w from rfl,append,append,List.count_append,power_add,power_add]
    exact compose (single h f p q hp i) e

theorem nontrivial (h : Shape P) {w : W} (hw : Realizes P (w.flatMap P) zero)
    (hn : w ≠ []) : 0 < w.count 0 := by
  by_cases e : 0 ∈ w
  · exact List.count_pos_iff.mpr e
  have he : 0 = low w := by
    apply Cong.eq
    intro n
    have hh := h.lower_word w e (List.replicate (n+1) true)
    rw [idWord hw,List.length_replicate,zeros,show (0:D)+low w=low w by dsolve] at hh
    exact hh
  have h1 := congrArg D.a he
  have h2 := congrArg D.b he
  simp [low] at h1 h2
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil w hn
  have h3 := List.count_pos_iff.mpr hi
  match i with
  | 0 => contradiction
  | 1 => omega
  | 2 => omega

theorem slope (h : Shape P) (f : Affine P A B C) (ha : odd A) (hb : odd B)
    (hp : spectrum P pulse) : A=B ∨ A= -B := by
  obtain ⟨n,_,w,hw,ht⟩ := (pulse_iff_consecutive _).mp hp
  apply root ha hb (w.count 0) (nontrivial h ht (by intro e;subst w;simp at hw))
  left
  apply Cong.eq
  intro j
  have e := affine_word h f w (false::List.replicate j true) (List.replicate (j+1) true)
    (by simp)
  rw [idWord ht,idWord ht,List.length_cons,List.length_replicate] at e
  have he : gap (false::List.replicate j true) (List.replicate (j+1) true) = 1 := by
    rw [gap,code,zeros,zeros,digit];dsolve
  rwa [he,show power A (w.count 0)*1=power A (w.count 0) by dsolve,
    show power B (w.count 0)*1=power B (w.count 0) by dsolve] at e

def move (d : D) (w : W) : D :=
  ⟨(w.count 1:Int)+(w.count 0:Int)*d.a,(w.count 2:Int)+(w.count 0:Int)*d.b⟩

theorem trans_word (h : Shape P) (f : Affine P 1 1 C) (w : W) (p : Bits) :
    Cong p.length (code (applyW P w p)) (code p+move C w) := by
  induction w generalizing p with
  | nil => rw [nil,show code p+move C []=code p by apply D.ext <;> simp [move]]
           exact Cong.refl _ _
  | cons i w ih =>
    have e := ih (applyW P [i] p)
    rw [app_length] at e
    have first : Cong p.length (code (applyW P [i] p)) (code p + move C [i]) := by
      match i with
      | 0 =>
        have he := f p
        rw [show 1 * code (applyW P [0] p) = code (applyW P [0] p) by dsolve,
          show 1 * code p = code p by dsolve] at he
        rwa [show move C [0]=C by apply D.ext <;> simp [move]]
      | 1 =>
        rw [show move C [1]=1 by apply D.ext <;> simp [move]]
        exact (h.lower p).1
      | 2 =>
        rw [show move C [2]=pi by apply D.ext <;> simp [move]]
        exact (h.lower p).2
    rw [show i::w=[i]++w from rfl,append,show code p + move C ([i]++w) =
      code p+move C [i]+move C w by apply D.ext <;>
        simp only [a_add,b_add,move,List.count_append,Int.natCast_add] <;> grind]
    exact e.trans (first.add (Cong.refl _ _))

end ClockSpectra.RadixGeneral
