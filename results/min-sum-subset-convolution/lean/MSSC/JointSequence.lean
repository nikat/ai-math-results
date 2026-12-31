import MSSC.JointStage
import MSSC.JointBits

/-!
Run the capped selector over all coordinates. Drop only the current
moving pool after a step. Preserve the original denominator and the
original number of pools as the active list shrinks.
-/
namespace MSSC.Joint
open Select

abbrev Digit := Nat × Choice

def survive (ds : List Digit) (e : Event) : Bool :=
  ds.all (fun d => hit d.1 d.2 e)

def Safe (ds : List Digit) : Prop :=
  ∀ d ∈ ds, 0 < d.1 ∧ 0 < d.2.1

def walk (D B A : Nat) : Nat → Pool → List Pool → List Nat → List Digit
  | m,g,P::rest,b::bs =>
    let u := 2^b
    let p := 8*u
    let c := choose D B A (m*u) p g P rest
    (p,c) :: walk D B A (m*u) (applyDigit p c g) (screen p c rest) bs
  | _,_,_,_ => []

/-- A certificate of the bound on each selected moving pool, with
the already imposed digits applied to all remaining pools. -/
def Caps (A B : Nat) : Nat → List Pool → List Nat → List Digit → Prop
  | _,[],[],[] => True
  | m,P::rest,b::bs,(p,c)::ds =>
    p = 8*2^b ∧ c ∈ choices p B ∧ allowed A (m*2^b) p P c = true ∧
      Caps A B (m*2^b) (screen p c rest) bs ds
  | _,_,_,_ => False

variable {D B A m : Nat} {ps qs : List Pool}

theorem Invariant.sublist (h : Invariant D B A m ps) (s : qs.Sublist ps) :
    Invariant D B A m qs :=
  ⟨h.pos,h.fits.sublist s,h.small.sublist s,
    Nat.le_trans (Nat.mul_le_mul_left m (mass_redact_sublist D s)) h.bound⟩

def mistakes (g : Pool) (ds : List Digit) : Nat :=
  ((g.events.filter (survive ds)).filter bad).length

theorem mistakes_cons (g : Pool) (p : Nat) (c : Choice) (ds : List Digit) :
    mistakes g ((p,c)::ds) = mistakes (applyDigit p c g) ds := by
  simp only [mistakes,applyDigit,List.filter_filter,survive,List.all_cons,Bool.and_comm]

theorem moving_screen (p : Nat) (c : Choice) (h : ∀ R ∈ ps, Moving R) :
    ∀ R ∈ screen p c ps, Moving R := by
  intro R hr
  obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp hr
  exact (h _ hq).applyDigit _ _

theorem walk_spec (hb : 0 < B) (bs : List Nat) {g : Pool}
    (start : Invariant D B A m (g::ps)) (len : ps.length = bs.length)
    (mov : ∀ R ∈ ps, Moving R) :
    let ds := walk D B A m g ps bs
    Safe ds ∧ Caps A B m ps bs ds ∧
    m*2^bs.sum * mistakes g ds ≤ A*g.cap := by
  induction bs generalizing m g ps with
  | nil =>
    cases ps with
    | cons => contradiction
    | nil =>
      refine ⟨by simp [walk,Safe],trivial,?_⟩
      have k := start.bound_one (R:={g with events := g.events.filter bad}) List.mem_cons_self
      simpa [walk,mistakes,survive] using k
  | cons b bs ih =>
    cases ps with
    | nil => contradiction
    | cons P rest =>
      let u := 2^b
      let p := 8*u
      let c := choose D B A (m*u) p g P rest
      have pos : 0 < u := Nat.pow_pos (by decide)
      obtain ⟨ok,report,full⟩ := choose_spec start (mov P List.mem_cons_self) hb u pos
      have sub : (applyDigit p c g :: screen p c rest).Sublist
          (screen p c (g::P::rest)) := by
        exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
      obtain ⟨safe,caps,bound⟩ := ih (full.sublist sub)
        (by rw [screen_length]; exact Nat.succ.inj len)
        (moving_screen p c (fun R hr => mov R (List.mem_cons_of_mem _ hr)))
      rw [walk]
      refine ⟨?_,⟨rfl,ok,report,caps⟩,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|tail
        · have hp : 0 < p := Nat.mul_pos (by decide) pos
          exact ⟨hp,Greedy.modulus_pos hp ok⟩
        · exact safe d tail
      · rw [mistakes_cons,List.sum_cons,Nat.pow_add,←Nat.mul_assoc]
        exact bound

def coordinates (B K : Nat) (g : Pool) (ps : List Pool) : List Digit :=
  walk (common (g::ps)) B (g::ps).length 1 g ps (bits K)

theorem coordinates_spec {K N : Nat} {g : Pool} (hb : 0 < B) (hk : 0 < K)
    (size : g.cap = K*N) (fit : ∀ R ∈ g::ps, R.events.length ≤ R.cap)
    (small : SmallPools B (g::ps)) (len : ps.length = (bits K).length)
    (mov : ∀ R ∈ ps, Moving R) :
    let ds := coordinates B K g ps
    Safe ds ∧ Caps (ps.length+1) B 1 ps (bits K) ds ∧
      2 * mistakes g ds ≤ N := by
  obtain ⟨safe,caps,bound⟩ := walk_spec hb _ (initial fit small) len mov
  refine ⟨safe,caps,?_⟩
  change 1 * 2^(bits K).sum * mistakes g (coordinates B K g ps) ≤ (ps.length + 1)*g.cap at bound
  rw [Nat.one_mul,size,len] at bound
  have a := Nat.le_trans (Nat.mul_le_mul_right _ (bits_suffice K)) bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < (bits K).length + 1) hk)
  rw [Nat.mul_assoc _ K N]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) a

end MSSC.Joint
