import MSSC.FloorFilterHalve

/-! Moving events can repeat. Each event has one last nonzero tag
coefficient, which must be a unit sign. Its other terms only depend
on tags at lower positions. A target list is used in the analysis,
while the score counts matching occurrences and offsets directly. -/

namespace MSSC.FloorFilter.Tags
open MSSC.Filter MSSC.Select

abbrev Table := Nat → Nat

def put (g : Table) (v a : Nat) : Table := fun i => if i = v then a else g i

structure Event where
  last : Nat
  neg : Bool
  rest : Table → Int
  prior : ∀ g f, (∀ i, i < last → g i = f i) → rest g = rest f

namespace Event
variable (e : Event)

def eval (g : Table) (t : Nat) : Int := if e.neg then e.rest g - t else e.rest g + t

def result (g : Table) := e.eval g (g e.last)

def need (g : Table) (u : Nat) : Int := if e.neg then e.rest g - u else (u:Int) - e.rest g

def target (g : Table) (m u : Nat) := (e.need g u % m).toNat

def matched (g : Table) (t q u : Nat) :=
  e.eval g t % q == (u:Int) % q

theorem match_iff (g : Table) (t q u : Nat) :
    e.matched g t q u = true ↔ e.need g u % q = (t:Int) % q := by
  rw [matched,beq_iff_eq,eval,need]
  by_cases h : e.neg = true
  · rw [ite_eq_left h,ite_eq_left h,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show e.rest g - t - u = e.rest g - u - t by omega]
  · rw [ite_eq_right h,ite_eq_right h,eq_comm (a:= _ % (q:Int)) (b:=(u:Int) % q),
      Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (u:Int) - (e.rest g+t) = (u:Int) - e.rest g - t by omega]

theorem target_mod (g : Table) {t q m : Nat} (u : Nat)
    (hm : 0 < m) (ht : t < q) (hq : q ∣ m) :
    e.matched g t q u = true ↔ e.target g m u % q = t := by
  have he : (e.target g m u:Int) = e.need g u % m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have d : (q:Int) ∣ (m:Int) := by
    obtain ⟨a,rfl⟩ := hq
    exact ⟨a,Int.natCast_mul _ _⟩
  rw [match_iff,← Int.ofNat_inj,Int.natCast_emod,he,Int.emod_emod_of_dvd _ d,
    Int.emod_eq_of_lt (show 0 ≤ (t:Int) by omega) (by omega)]

theorem put_eq {g : Table} {i : Nat} (h : e.last = i) (a : Nat) :
    e.result (put g i a) = e.eval g a := by
  have r := e.prior (put g i a) g (fun j hj => ite_eq_right (by omega))
  simp only [result,eval,r,h,put,↓reduceIte]

theorem earlier {g : Table} {i : Nat} (h : e.last < i) (a : Nat) :
    e.result (put g i a) = e.result g := by
  have r := e.prior (put g i a) g (fun j hj => ite_eq_right (by omega))
  simp only [result,eval,r,show put g i a e.last = g e.last from ite_eq_right (by omega)]

end Event

def targets (xs : List Event) (os : List Nat) (g : Table) (m : Nat) :=
  xs.flatMap fun e => os.map (e.target g m)

def score (xs : List Event) (os : List Nat) (g : Table) (q t : Nat) :=
  (xs.map fun e => os.countP (e.matched g t q)).sum

def pay (xs : List Event) (os : List Nat) (g : Table) (q : Nat) :=
  (xs.map fun e => os.countP (fun u : Nat => e.result g % q == (u:Int) % q)).sum

theorem length_targets (xs : List Event) (os : List Nat) (g : Table) (m : Nat) :
    (targets xs os g m).length = xs.length * os.length := by
  induction xs with
  | nil => simp [targets]
  | cons e xs ih =>
    unfold targets at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem score_eq (xs : List Event) (os : List Nat) (g : Table) {t q m : Nat}
    (hm : 0 < m) (ht : t < q) (hq : q ∣ m) :
    score xs os g q t = tally (targets xs os g m) q t := by
  rw [score,tally,targets,List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [Function.comp_apply,List.countP_map]
  exact List.countP_congr fun u _ => by
    rw [Function.comp_apply,beq_iff_eq]
    exact e.target_mod g u hm ht hq

theorem same_choice (xs : List Event) (os : List Nat) (g : Table) (k : Nat) :
    choose (score xs os g) k = choose (tally (targets xs os g (2^k))) k := by
  apply choose_congr
  intro j hj t ht
  have d := Nat.pow_dvd_pow 2 (show j+1 ≤ k by omega)
  have a : t+2^j < 2^(j+1) := by rw [Nat.pow_succ]; omega
  rw [score_eq xs os g (Nat.two_pow_pos _) (Nat.lt_of_le_of_lt (Nat.le_add_right ..) a) d,
    score_eq xs os g (Nat.two_pow_pos _) a d]

end MSSC.FloorFilter.Tags
