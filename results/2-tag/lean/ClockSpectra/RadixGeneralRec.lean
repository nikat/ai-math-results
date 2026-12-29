import ClockSpectra.RadixGeneralGrade

/-! The same-stripe recursion below a nonzero gap. -/
namespace ClockSpectra.RadixGeneral

def Recurs (f : Act) (d e : D) :=
  Node f false (fun x => if x then f ⋆ T d ⋆ f else T e)
def FiniteDepth (f : Act) := ∃ n a, Grade n f a
variable {f : Act} {d e : D}

theorem Recurs.raise (h : Recurs f d e) (g : FiniteDepth (f ⋆ T d ⋆ f)) :
    FiniteDepth f := by
  obtain ⟨n,a,ha⟩ := g
  refine ⟨n+1,pi*(scale (2^n) e+a),_,_,fun x => if x then a else scale (2^n) e,h,?_,rfl⟩
  intro x
  cases x
  · exact gradeT _ _
  · exact ha

theorem Recurs.descend (h : Recurs f d e) (hd : bit d=false) :
    Recurs (f ⋆ T d ⋆ f) (carry true d) (e + carry true d + e) := by
  unfold Recurs at *
  have hm := (h.join (nodeT d)).join h
  have ec : carry false d=carry true d := by simp [carry,hd,digit]
  simp only [hd,Bool.xor_false] at hm
  have aux : (fun x => (if x then f ⋆ T d ⋆ f else T e) ⋆ T (carry x d) ⋆
        (if x then f ⋆ T d ⋆ f else T e)) =
      (fun x => if x then f ⋆ T d ⋆ f ⋆ T (carry true d) ⋆ (f ⋆ T d ⋆ f)
        else T (e+carry true d+e)) := by
    funext x
    cases x
    · simp [ec,T_add]
    · rfl
  rwa [aux] at hm

theorem fixed_translation {w : D} (hw : bit w=true)
    (he : Node f true (fun x =>
      if x then f ⋆ T (carry true w - w) else T (carry false w - w) ⋆ f)) :
    f = T w := by
  have hr (x) : T (carry x w - w) ⋆ T w=T (carry x w) := by
    rw [T_add,show carry x w-w+w=carry x w by dsolve]
  have hl (x) : T w ⋆ T (carry x w - w)=T (carry x w) := by
    rw [T_add,show w+(carry x w-w)=carry x w by dsolve]
  have aux (n) (p : Bits) (hp : p.length=n) : f p=T w p := by
    induction n generalizing p with
    | zero => rw [List.eq_nil_of_length_eq_zero hp,he.1,T]
    | succ n ih =>
      cases p with
      | nil => simp at hp
      | cons x p =>
        simp only [List.length_cons,Nat.succ.injEq] at hp
        rw [he.2,T,hw]
        cases x
        · change _ :: f (T _ p) = _
          rw [ih _ (by simp [hp])]
          exact congrArg (List.cons _) (congrFun (hr false) p)
        · change _ :: T _ (f p) = _
          rw [ih p hp]
          exact congrArg (List.cons _) (congrFun (hl true) p)
  exact funext fun p => aux _ p rfl

theorem Recurs.odd (h : Recurs f d e) (hd : bit d=true) :
    FiniteDepth (f ⋆ T d ⋆ f) := by
  let w := -((1+pi*(carry true d+e))*(pi+1))
  have hw : bit w=true := by simp [bit,w]
  have hu : carry true w-w=carry true d+e := by
    apply D.ext <;> simp only [carry,hw] <;> simp [digit,w,carry,hd] <;> omega
  have hv : carry false w-w=e+carry false d := by
    apply D.ext <;> simp only [carry,hw] <;> simp [digit,w,carry,hd] <;> simp [bit] at hd <;> omega
  refine ⟨0,w,fixed_translation hw ?_⟩
  unfold Recurs at h
  have hm := (h.join (nodeT d)).join h
  simp only [hd,Bool.xor_false,Bool.false_xor] at hm
  refine ⟨hm.1,?_⟩
  intro x xs
  rw [hm.2]
  cases x
  · simp [hv,T_add]
  · simp [hu,←assoc (f ⋆ T d ⋆ f) (T (carry true d)) (T e),T_add]

theorem Recurs.finite (h : Recurs f d e) (hd : d ≠ 0) : FiniteDepth f := by
  have hn : ∃ n, ¬Cong (n+1) d 0 := by
    apply Classical.byContradiction
    intro he
    exact hd (Cong.eq (fun n => Classical.byContradiction (fun hi => he ⟨n,hi⟩)))
  obtain ⟨n,hn⟩ := hn
  clear hd
  induction n generalizing f d e with
  | zero =>
    cases hb : bit d
    · have hr := recover true d
      rw [hb,Bool.xor_false,digit] at hr
      exact False.elim (hn ⟨carry true d,by rw [power,power];exact (show d=0+d by dsolve).trans (hr.symm.trans (by dsolve))⟩)
    · exact h.raise (h.odd hb)
  | succ n ih =>
    cases hb : bit d
    · apply h.raise
      apply ih (h.descend hb)
      intro hc
      have hr := recover true d
      rw [hb,Bool.xor_false,digit,show (0:D)+d=d by dsolve,
        show (0:D)+pi*carry true d=pi*carry true d by dsolve] at hr
      have he := hc.succ
      rw [hr,show pi*0=0 by dsolve] at he
      exact hn he
    · exact h.raise (h.odd hb)

end ClockSpectra.RadixGeneral
