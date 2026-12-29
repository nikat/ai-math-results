import HeapBounds.ReflectRoute

/-! Correctness of the integer traversal for arbitrary child prices.
No positivity assumption on the input weights is used. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Guard Guard.Letter Guard.Mark Guard.Law
noncomputable section

theorem I.dot_nil (q : ℝ) (x : I) : I.dot q x (fun _ => 0) = 0 := by
  induction x with
  | nil => rfl
  | node n l r hl hr => simp [I.dot,hl,hr]

theorem I.dot_add_f (q : ℝ) (x : I) (f g : Price) :
    I.dot q x (fun w => f w + g w) = I.dot q x f + I.dot q x g := by
  simpa using I.linear q x 1 f g

theorem I.dot_mul_f (q : ℝ) (x : I) (a : ℝ) (f : Price) :
    I.dot q x (fun w => a * f w) = a * I.dot q x f := by
  simpa [I.dot_nil] using I.linear q x a f (fun _ => 0)

theorem I.exchange {α : Type} (q : ℝ) (x : I) (d : Law α) (f : α → Price) :
    I.dot q x (fun w => eval d (fun e => f e w)) =
      eval d (fun e => I.dot q x (f e)) := by
  induction d with
  | nil => simp [I.dot_nil]
  | cons e d ih =>
    rcases e with ⟨k,e⟩
    simp only [eval_cons,I.linear,ih]

def faithful (m : ℕ) (x : I) (v : Mark → Form) :=
  (∀ t, ((v t).n:ℝ) = I.dot (den m) x (fun _ => 1)) ∧
  ∀ t f g, (v t).value f g = I.dot (den m) x (fun w => cost m w t f g)

theorem route_dot {m : ℕ} (hm : 1 < m) {x : I} {v : Mark → Form}
    (h : faithful m x v) (t : Mark) (a : Letter) (f g : Price) :
    (route m v t a).value f g = den m * I.dot (den m) x
      (fun w => cost m (a::w) t f g) := by
  rw [route_value hm h.1]
  congr 1
  let z : Step → Price := fun e w =>
    e.charge * 1 + cost m w e.next (fun u => f (e.emit false u))
      (fun u => g (e.emit true u))
  have eq : (fun w => cost m (a::w) t f g) =
      fun w => eval (transitions m t a) (fun e => z e w) := by
    ext w
    simp only [cost,z,mul_one]
  rw [eq,I.exchange]
  simp only [z,I.linear,h.2]

theorem walk_ok {m : ℕ} (hm : 1 < m) (x : I) : faithful m x (walk m x) := by
  induction x with
  | nil => simp [faithful,walk,nothing,Form.value,I.dot]
  | node n l r hl hr =>
    constructor
    · intro t
      simp only [walk,join,base,Int.cast_add,route_n hm hl.1,route_n hm hr.1,I.dot]
      ring
    · intro t f g
      simp only [walk,join_value,route_dot hm hl,route_dot hm hr]
      simp only [base,Form.value,I.dot,cost,Int.cast_zero]
      ring

theorem difference_ok {m : ℕ} (hm : 1 < m) (x : I) (f g : Price) :
    (difference m x).value f g =
      (2*(m:ℝ)-1) * I.dot (den m) x (fun w => change m w f g) := by
  have h := walk_ok hm x
  have pos : (1:ℝ) < m := by exact_mod_cast hm
  have d : 2*(m:ℝ)-1 ≠ 0 := by linarith
  let p : ℤ := 2*(m:ℤ)-1
  let y := join (weight (-p) (walk m x (.D false)))
    (join (weight (m-1) (walk m x (.E false))) (weight m (walk m x (.E true))))
  have e : (difference m x).value f g =
      y.value f g + p * ((walk m x (.D false)).n:ℝ) := by
    simp only [difference,y,p,Form.value,Int.cast_add,Int.cast_mul]
    ring
  rw [e]
  simp only [y,p,join_value,weight_value,h.1,h.2,change,Regroup.guardDelta,sub_eq_add_neg 1 (cost _ _ _ _ _),
    ← neg_one_mul (cost _ _ _ _ _),I.dot_add_f,I.dot_mul_f]
  push_cast
  field_simp
  ring

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.difference_ok
