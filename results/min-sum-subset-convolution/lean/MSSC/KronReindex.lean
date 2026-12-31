import MSSC.KronSums

/-! Reindex finite word sums by any explicit pair of inverse maps. -/
namespace MSSC.Kron
variable {p q n m : Nat}

theorem sigma_eq_zero (f : Fin p → Int) (h : ∀ i, f i = 0) : sigma p f = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have tail := ih (fun i => f i.succ) (fun i => h _)
    unfold sigma at *
    rw [List.ofFn_succ,List.sum_cons,h,tail,Int.add_zero]

theorem sigma_single (i : Fin p) (f : Fin p → Int) (off : ∀ a, a ≠ i → f a = 0) :
    sigma p f = f i := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    have step : sigma (p+1) f = f 0 + sigma p (fun a => f a.succ) := by
      rw [sigma,List.ofFn_succ,List.sum_cons]
      rfl
    rw [step]
    cases i using Fin.cases with
    | zero =>
      rw [sigma_eq_zero _ (fun a => off _ a.succ_ne_zero),Int.add_zero]
    | succ i =>
      rw [off 0 (Ne.symm i.succ_ne_zero),Int.zero_add]
      exact ih i _ (fun a ne => off _ (fun eq => ne (Fin.succ_inj.mp eq)))

@[simp] theorem sigma_delta (i : Fin p) (f : Fin p → Int) :
    sigma p (fun a => if a = i then f a else 0) = f i := by
  rw [sigma_single i _ (fun a ne => ite_eq_right ne),ite_eq_left rfl]

theorem sum_eq_zero (f : Word p n → Int) (h : ∀ x, f x = 0) : sum p n f = 0 := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [sum]
    exact sigma_eq_zero _ (fun a => ih _ (fun x => h _))

theorem sum_single (x : Word p n) (f : Word p n → Int) (off : ∀ a, a ≠ x → f a = 0) :
    sum p n f = f x := by
  induction n with
  | zero =>
    have eq : x = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [eq]; rfl
  | succ n ih =>
    have empty (a : Fin p) (ne : a ≠ x (Fin.last n)) :
        sum p n (fun y => f (snoc y a)) = 0 := by
      apply sum_eq_zero
      intro y
      apply off
      intro eq
      exact ne (by rw [← eq,snoc_last])
    rw [sum,sigma_single _ _ empty]
    let y : Word p n := fun i => x i.castSucc
    have supported (z : Word p n) (ne : z ≠ y) :
        f (snoc z (x (Fin.last n))) = 0 := by
      apply off
      intro eq
      apply ne
      funext i
      exact (snoc_cast z _ i).symm.trans (congrFun eq i.castSucc)
    rw [ih y _ supported]
    exact congrArg f (snoc_eta x)

@[simp] theorem sum_delta [DecidableEq (Word p n)] (x : Word p n) (f : Word p n → Int) :
    sum p n (fun a => if a = x then f a else 0) = f x := by
  rw [sum_single x _ (fun a ne => ite_eq_right ne),ite_eq_left rfl]

theorem sum_reindex (e : Word p n → Word q m) (d : Word q m → Word p n)
    (de : ∀ x, d (e x) = x) (ed : ∀ y, e (d y) = y) (f : Word q m → Int) :
    sum p n (fun x => f (e x)) = sum q m f := by
  classical
  let term (x : Word p n) (y : Word q m) : Int := if y = e x then f y else 0
  have rows (x : Word p n) : sum q m (term x) = f (e x) := sum_delta (e x) f
  have cols (y : Word q m) : sum p n (fun x => term x y) = f y := by
    have off (x : Word p n) (ne : x ≠ d y) : term x y = 0 := by
      apply ite_eq_right
      intro eq
      exact ne (by rw [eq,de])
    rw [sum_single _ _ off]
    simp [term,ed]
  rw [← funext rows,sum_swap p n q m term,funext cols]

end MSSC.Kron
