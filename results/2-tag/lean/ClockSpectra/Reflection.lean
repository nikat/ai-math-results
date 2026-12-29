import ClockSpectra.ReflectAction
import ClockSpectra.ReflectWitness

/-! A sharp lower bound for every cap at least three. -/
namespace ClockSpectra.Reflect

theorem bits_inj {x y : Int} (h : bits x = bits y) : x = y := by
  suffices ∀ (k : Nat) (a b : Int), a - b ≤ k → b - a ≤ k → bits a = bits b → a = b by
    exact this ((x-y).natAbs) x y (by omega) (by omega) h
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro a b ha hb he
    have h0 := congrFun he 0
    simp only [bits,decide_eq_decide] at h0
    have h1 : bits (a/2) = bits (b/2) := by funext n; exact congrFun he (n+1)
    have := ih (a/2) (b/2) (by omega) (by omega) h1
    omega

theorem complement (n : Int) : add (bits n) omegaMask = bits (-1-n) := by
  funext j
  induction j generalizing n with
  | zero =>
    simp [bits,add,omegaMask]
    by_cases h : n % 2 = 1
    · simp [h,show (-1-n)%2 ≠ 1 by omega]
    · simp [h,show (-1-n)%2 = 1 by omega]
  | succ j ih =>
    have he : (-1-n)/2 = -1-n/2 := by omega
    change add (bits (n/2)) omegaMask j = bits ((-1-n)/2) j
    rw [he,ih]

/-- A positive translation can use every letter as a unit shift. The
orientation-reversing case spends at least one letter on a reflection. -/
theorem affine (m : Nat) (w : List Letter) :
    (∃ c : Int, c.natAbs ≤ w.length ∧
      ∀ n : Int, action (table m) (w.flatMap (table m)) (bits n) = bits (n+c)) ∨
    (∃ c : Int, c.natAbs + 1 ≤ w.length ∧
      ∀ n : Int, action (table m) (w.flatMap (table m)) (bits n) = bits ((m : Int)-1-n+c)) := by
  have az (p : Mask) : add p zero = p := by funext i; simp [add,zero]
  induction w with
  | nil =>
    left
    refine ⟨0,by decide,fun n => ?_⟩
    have he := (stream_iff.mp (realizes_nil (table m))).2 (bits n)
    simpa [az] using he
  | cons i w ih =>
    simp only [List.length_cons,List.flatMap_cons,action_append]
    rcases ih with ⟨c,hc,ha⟩ | ⟨c,hc,ha⟩
    · cases i with
      | X => exact .inr ⟨c,by omega,fun n => by rw [x_action,ha]⟩
      | Y => exact .inl ⟨1+c,by omega,fun n => by rw [y_action,ha,Int.add_assoc]⟩
      | E => exact .inl ⟨c,by omega,fun n => by
          rw [show table m .E = [] from rfl, (stream_iff.mp (realizes_nil (table m))).2]
          simpa [az] using ha n⟩
    · cases i with
      | X => exact .inl ⟨c,by omega,fun n => by rw [x_action,ha]; congr 1; omega⟩
      | Y => exact .inr ⟨c-1,by omega,fun n => by rw [y_action,ha]; congr 1; omega⟩
      | E => exact .inr ⟨c,by omega,fun n => by
          rw [show table m .E = [] from rfl, (stream_iff.mp (realizes_nil (table m))).2]
          simpa [az] using ha n⟩

theorem token_bound (m k : Nat) (h : TokenLength (table m) omegaMask k) : m+1 ≤ k := by
  obtain ⟨w,rfl,hw⟩ := h
  have eq (n : Int) := ((stream_iff.mp hw).2 (bits n)).trans (complement n)
  rcases affine m w with ⟨c,_,ha⟩ | ⟨c,hc,ha⟩
  · have h0 := bits_inj ((ha 0).symm.trans (eq 0))
    have h1 := bits_inj ((ha 1).symm.trans (eq 1))
    omega
  · have h0 := bits_inj ((ha 0).symm.trans (eq 0))
    omega

theorem minimum_linear (m : Nat) :
    Minimum (ProgramLength (table m) omegaMask) (2*m+3) := by
  obtain ⟨h,h'⟩ := witness_correct m
  refine ⟨⟨_,h,h'⟩,?_⟩
  intro k hk
  have he : omegaMask = prepend true omegaMask := by funext i; cases i <;> rfl
  rw [he,length_with_eraser (e := Letter.E) rfl] at hk
  obtain ⟨d,hd,ht⟩ := hk
  have := token_bound m d ht
  simp at hd
  omega

end ClockSpectra.Reflect
