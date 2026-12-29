import HeapBounds.ReduceShortProof
import HeapBounds.EraseLaw
import HeapBounds.EdgeSubset

/-! Every signed endpoint can be checked using only words L^i H^j.
Two additional reference prices for the safe source carry no weight. -/
namespace HeapBounds.Truncation.Concrete.Count.Unique.Short
open TermCheck.Payload TermCheck.PrefixData Boundary Execute Reduce
open Reduce.Short
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option Elab.async false

def full : List Demand :=
  ⟨.safe,[.L],⟨7303479959866859,903293923770000⟩⟩ ::
  ⟨.safe,[.L,.L],⟨535454600187379643,37938344798340000⟩⟩ :: rows

def terminal (e : Demand) := simple (bits e)
def base := full.filter terminal

def link (t : List Demand) (e : Demand) (a b : Routing.Word) (k : ℕ) :=
  (bits e == run a b k) &&
  match lookup t e.source (a ++ [true]), lookup t e.source (a ++ [true,true]),
      lookup t e.source (a ++ false::b) with
  | some x, some y, some u =>
    terminal x && terminal y && linear k x.expected y.expected u.expected e.expected
  | _, _, _ => false

def valid (t : List Demand) (e : Demand) : Bool :=
  if terminal e then true else
    let a := (bits e).takeWhile Bool.not
    let xs := (bits e).dropWhile Bool.not
    if xs.take 2 == [true,true] then link t e a (xs.drop 3) 2
    else link t e a (xs.drop 2) 1

noncomputable section

theorem apply_link {t : List Demand} {e : Demand}
    (q : (t.filter terminal).all test = true)
    (ih : ∀ u ∈ t, (bits u).length < (bits e).length → test u = true)
    (a b : Routing.Word) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (h : link t e a b k = true) : test e = true := by
  rw [link,Bool.and_eq_true] at h
  obtain ⟨he,r⟩ := h
  have hw := eq_of_beq he
  cases hx : lookup t e.source (a ++ [true]) with
  | none => rw [hx] at r; contradiction
  | some x =>
    cases hy : lookup t e.source (a ++ [true,true]) with
    | none => rw [hx,hy] at r; contradiction
    | some y =>
      cases hu : lookup t e.source (a ++ false::b) with
      | none => rw [hx,hy,hu] at r; contradiction
      | some u =>
        rw [hx,hy,hu] at r
        simp only [Bool.and_eq_true] at r
        obtain ⟨⟨px,py⟩,eq⟩ := r
        obtain ⟨mx,sx,wx⟩ := find_ok hx
        obtain ⟨my,sy,wy⟩ := find_ok hy
        obtain ⟨mu,su,wu⟩ := find_ok hu
        have ex := to_price (List.all_eq_true.mp q x (List.mem_filter.mpr ⟨mx,px⟩))
        have ey := to_price (List.all_eq_true.mp q y (List.mem_filter.mpr ⟨my,py⟩))
        have eu := to_price (ih u mu (by
          simp only [wu,hw,run,List.length_append,List.length_cons,List.length_replicate]
          omega))
        rw [sx,wx] at ex
        rw [sy,wy] at ey
        rw [su,wu] at eu
        apply agree_of_price (entry e.source e.word) _ (of_decide_eq_true eq).2.2.2.1
        change plainCost (inputs e.source) e.word = _
        rw [← word_of_bits e,hw,encoded Erase.one (twice Erase.one) _ _ _ _ hk,
          ex,ey,eu,linear_price eq]

theorem restore {t : List Demand} (p : t.all (valid t) = true)
    (q : (t.filter terminal).all test = true) : t.all test = true := by
  apply List.all_eq_true.mpr
  suffices ∀ n : ℕ, ∀ e ∈ t, (bits e).length = n → test e = true from
    fun e he => this _ e he rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e he hn
    cases ht : terminal e with
    | true => exact List.all_eq_true.mp q e (List.mem_filter.mpr ⟨he,ht⟩)
    | false =>
      have h := List.all_eq_true.mp p e he
      have k : ∀ u ∈ t, (bits u).length < (bits e).length → test u = true := by
        intro u hu hlt
        rw [hn] at hlt
        exact ih _ hlt u hu rfl
      simp only [valid,ht,Bool.false_eq_true,ite_false] at h
      split at h
      · exact apply_link q k _ _ 2 (Or.inr rfl) h
      · exact apply_link q k _ _ 1 (Or.inl rfl) h

end
end HeapBounds.Truncation.Concrete.Count.Unique.Short
