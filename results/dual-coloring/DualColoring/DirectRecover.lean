import DualColoring.DirectSelect

/-!
# Forward cache and deterministic recovery

Each entry stores its initial weighted table, its plan and its root.
Descending recovery needs only these saved entries and the current
whole product. A guard in the proof forbids choosing a dead leaf.
-/

namespace DualColoring.Direct
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Square Projection Substitution Convolution Circuit Sieve

variable {F : Type} [Field F] (ct : ∀ x : F, x + x = 0)
    (K : Kernel) (a : Nat → F) (y : Edge → F)

structure Record where
  initial : Algebra ct K.t
  plan : Plan ct K.t
  answer : Algebra ct K.t

structure Book where
  entries : List (Record ct K)
  product : Algebra ct K.t

def get (B : Book ct K) (v : Nat) : Record ct K :=
  B.entries[v]?.getD ⟨0,⟨[],0⟩,0⟩

def build (B : Book ct K) (v : Nat) (hv : v < K.N) : Record ct K :=
  let f := table ct K y v hv
  let r := prepare ct K a v (fun i => (get ct K B i).answer)
  ⟨f,r,runMap ct K r f⟩

def forward : Nat → Book ct K
  | 0 => ⟨[],1⟩
  | v+1 =>
    let B := forward v
    if hv : v < K.N then
      let r := build ct K a y B v hv
      ⟨B.entries ++ [r],r.answer * B.product⟩
    else B

structure Stored (v : Nat) (hv : v < K.N) (r : Record ct K) : Prop where
  init : r.initial = table ct K y v hv
  correct : r.answer = roots ct K a y v
  evaluate : runMap ct K r.plan r.initial = r.answer
  hom : IsEndo (scalars (model ct K.t)) (runMap ct K r.plan)
  image : ∀ q ∈ Rows K v, runMap ct K r.plan (row ct K y v q) = effect ct K a y v q
  size : r.plan.saved.length = (Neigh K v).length
  calls : 2*r.plan.updates + (Neigh K v).length = (Neigh K v).length * (Neigh K v).length

structure Cached (n : Nat) (B : Book ct K) : Prop where
  len : B.entries.length = n
  good : ∀ v, v < n → ∀ hv : v < K.N, Stored ct K a y v hv (get ct K B v)
  eq : B.product = activeProd (roots ct K a y) (fun _ => true) n

theorem forward_correct (ha : Labels K a) (n : Nat) (hn : n ≤ K.N) :
    Cached ct K a y n (forward ct K a y n) := by
  induction n with
  | zero => exact ⟨rfl, by intro v hv; omega,rfl⟩
  | succ n ih =>
    have hn' : n < K.N := hn
    let B := forward ct K a y n
    let r := build ct K a y B n hn'
    have hb : Cached ct K a y n B := ih (by omega)
    have h (u : Nat) (hu : u<n) : (get ct K B u).answer = roots ct K a y u :=
      (hb.good u hu (by omega)).correct
    have right : Stored ct K a y n hn' r := by
      have he := prepare_eq ct K a y hn' ha h
      have count := compile_count ct K.t 0
        ((Neigh K n).map (fun u => Target ct K.t (a u) (get ct K B u).answer))
      simp only [List.length_map] at count
      exact ⟨rfl,map_root ct K a y hn' ha h,rfl,he.1,he.2,count.1,count.2⟩
    rw [forward]
    dsimp only
    rw [dite_eq_left hn']
    change Cached ct K a y (n+1) ⟨B.entries ++ [r], r.answer * B.product⟩
    constructor
    · simp [hb.len]
    · intro v hv hv'
      by_cases e : v=n
      · subst v
        have eq : get ct K ⟨B.entries ++ [r],r.answer * B.product⟩ n = r := by
          simp only [get, List.getElem?_append_right (Nat.le_of_eq hb.len),
            hb.len, Nat.sub_self]
          rfl
        rw [eq]
        exact right
      · have eq : get ct K ⟨B.entries ++ [r],r.answer * B.product⟩ v = get ct K B v := by
          simp only [get, List.getElem?_append_left (show v < B.entries.length by rw [hb.len]; omega)]
        rw [eq]
        exact hb.good _ (by omega) _
    · simp only [right.correct,hb.eq, activeProd, ↓reduceIte]

variable [DecidableEq F]

def recover (B : Book ct K) : Nat → Live → Algebra ct K.t → Blocks
  | 0, _, _ => []
  | v+1, s, z =>
    if s v then
      let r := get ct K B v
      let q := select ct K v (runMap ct K r.plan) (z*r.answer) (Neigh K v) r.initial z
      (v :: q.picked) :: recover B v (erase s q.picked) q.product
    else recover B v s z

theorem recover_correct (B : Book ct K) (hb : Cached ct K a y K.N B)
    (n : Nat) (hn : n ≤ K.N) (s : Live) (w z : Algebra ct K.t)
    (guard : Guard ((model ct K.t).label a) n s w)
    (ez : z = w * activeProd (roots ct K a y) s n)
    (nz : (model ct K.t).top z ≠ 0) :
    let p := recover ct K B n s z
    p ∈ parts K.G.choices n s ∧
    (model ct K.t).top (w * value ((model ct K.t).label a) ((model ct K.t).y y) p) ≠ 0 := by
  induction n generalizing s w z with
  | zero =>
    rw [ez] at nz
    exact ⟨List.mem_cons_self,nz⟩
  | succ v ih =>
    have hv : v<K.N := hn
    let h := roots ct K a y
    let m := activeProd h s v
    let r := get ct K B v
    let φ := runMap ct K r.plan
    have recd : Stored ct K a y v hv r := hb.good _ hv hv
    have small : Guard ((model ct K.t).label a) v s w := fun _ h => guard _ (by omega)
    dsimp only
    rw [recover, parts]
    by_cases hs : s v = true
    · rw [ite_eq_left hs,ite_eq_left hs]
      have val : z = w * (r.answer * m) := by
        rw [ez, activeProd, ite_eq_left hs, recd.correct]
      have remove : z*r.answer = w*m := by
        rw [val]
        calc
          _ = w*m*(r.answer*r.answer) := by grind
          _ = w*m := by rw [recd.correct, unit_root, mul_one]
      have eq : z = z*r.answer * φ r.initial := by
        rw [remove, show φ r.initial = r.answer from recd.evaluate,val, mul_comm r.answer m, mul_assoc]
      let d := select ct K v φ (z*r.answer) (Neigh K v) r.initial z
      have ss := select_root ct K y hv recd.hom (z*r.answer) _ _ recd.init eq nz
      have qmem : d.picked ∈ Rows K v := ss.1
      have good : (model ct K.t).top d.product ≠ 0 := ss.2.2
      let L' := (model ct K.t).label a
      let y' := (model ct K.t).y y
      let W := w * weight L' y' v d.picked
      have prodEq : d.product = W * (prod h d.picked * m) := by
        have e : d.product = z*r.answer * φ (row ct K y v d.picked) := ss.2.1
        rw [e, remove, show φ _ = _ from recd.image _ qmem]
        unfold W L' y' effect h
        grind
      have live : d.picked.all s = true := by
        by_cases yes : d.picked.all s = true
        · exact yes
        have nonempty : d.picked ≠ [] := fun e => yes (by rw [e]; rfl)
        have dead : W = 0 := weight_dead K.G.choices L' y' small
          ((List.mem_cons.mp qmem).resolve_left nonempty) yes
        rw [prodEq,dead,zero_mul,(model ct K.t).top_zero] at good
        contradiction
      obtain ⟨nd,earlier⟩ := opts_spec _ qmem
      have update : d.product = W * activeProd h (erase s d.picked) v := by
        rw [prodEq, ← erase_prod h (unit_root ct K a y) nd earlier (List.all_eq_true.mp live)]
      have g := guard_erase L' y' ((model ct K.t).label_square a) small d.picked
      obtain ⟨mem,nonzero⟩ := ih (by omega) _ W _ g update good
      constructor
      · apply List.mem_flatMap.mpr
        refine ⟨d.picked,qmem,?_⟩
        rw [ite_eq_left live]
        exact List.mem_map.mpr ⟨_,mem,rfl⟩
      · dsimp only
        rw [value, ← mul_assoc]
        exact nonzero
    · rw [ite_eq_right hs,ite_eq_right hs]
      rw [activeProd,ite_eq_right hs] at ez
      exact ih (by omega) s w z small ez nz



def score : F := (model ct K.t).top (forward ct K a y K.N).product

def solve : Option Blocks :=
  let B := forward ct K a y K.N
  if (model ct K.t).top B.product = 0 then none
  else some (recover ct K B K.N (fun _ => true) B.product)

theorem fail_iff : solve ct K a y = none ↔ score ct K a y = 0 := by
  simp [solve,score]

theorem solve_sound (ha : Labels K a) {p : Blocks} (ok : solve ct K a y = some p) :
    p ∈ eligible K.G K.N K.t := by
  let B := forward ct K a y K.N
  have hb := forward_correct ct K a y ha K.N (Nat.le_refl _)
  have nz : (model ct K.t).top B.product ≠ 0 := by
    intro eq
    rw [(fail_iff ct K a y).mpr eq] at ok
    contradiction
  have guard : Guard ((model ct K.t).label a) K.N (fun _ => true) 1 := by simp [Guard]
  have h := recover_correct ct K a y B hb K.N (Nat.le_refl _) (fun _ => true) 1 _ guard
    (by rw [one_mul]; exact hb.eq) nz
  have e : recover ct K B K.N (fun _ => true) B.product = p := by
    change (if (model ct K.t).top B.product = 0 then none else some _) = some p at ok
    rw [ite_eq_right nz] at ok
    exact Option.some.inj ok
  dsimp only at h
  rw [e,one_mul] at h
  obtain ⟨mem,nonzero⟩ := h
  apply mem_eligible.mpr
  refine ⟨mem,?_⟩
  have ne : ∀ b ∈ p, b ≠ [] := fun b hb' => ((K.G.parts_sound mem).2 b hb').1
  rw [(model ct K.t).value_top a y p ne,(tower ct K.t).rank] at nonzero
  exact Classical.byContradiction (fun hn => nonzero (ite_eq_right hn))

def summand (a : Nat → F) (y : Edge → F) (p : Blocks) :=
  vandermonde a p * Model.scalar y (tags p)

omit [DecidableEq F] in
theorem score_sum (ha : Labels K a) :
    score ct K a y = total (eligible K.G K.N K.t) (summand a y) := by
  have hb := forward_correct ct K a y ha K.N (Nat.le_refl _)
  rw [score,hb.eq,roots,circuit_eq_sum _ _ _ (model ct K.t).ct ((model ct K.t).label_square a)]
  suffices ∀ ps ⊆ parts K.G.choices K.N (fun _ => true),
      (model ct K.t).top (total ps (value ((model ct K.t).label a) ((model ct K.t).y y))) =
        total (ps.filter fun p => decide (Graph.gain p = K.t)) (summand a y) from
    this _ (List.Subset.refl _)
  intro ps
  induction ps with
  | nil => exact fun _ => (model ct K.t).top_zero
  | cons p ps ih =>
    intro sub
    have mem := sub (List.mem_cons_self ..)
    have ne : ∀ b ∈ p, b ≠ [] := fun b hb' => ((K.G.parts_sound mem).2 b hb').1
    rw [total, (model ct K.t).top_add, (model ct K.t).value_top a y p ne,
      (tower ct K.t).rank, ih (fun _ h => sub (List.mem_cons_of_mem _ h)), List.filter_cons]
    by_cases he : Graph.gain p = K.t
    · rw [ite_eq_left he, ite_eq_left (decide_eq_true he)]
      rfl
    · rw [ite_eq_right he,ite_eq_right (fun h => he (of_decide_eq_true h)),add_comm,add_zero]

end DualColoring.Direct
