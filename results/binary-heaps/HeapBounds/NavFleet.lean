import HeapBounds.NavFlat

/-! Hide currently inactive blocks behind an ordinary visit interface.
The preparation step can be an identity, an orientation, or a guard.
It is used exactly once, even under arbitrary future ancestors. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

/-- Preparation of an ordinary state, performed only on the first
visit. If no visit occurs, the original terminal code is used. -/
structure Reservation (b : Band) where
  start : b.l.S
  actions : Step b.a.S 3
  play : (b.l.S → Prog) → Prog
  law : ∀ (t : Target) (c : Ctx) (w : b.l.S → Prog) (f : b.a.S → ℝ),
    b.l.onState t c w f → t.Paid (c.plug (b.l.body start)) (play w) (actions.price f)

namespace Reservation
variable (b : Band)

def skip (s : b.l.S) : Reservation b where
  start := s
  actions := (Step.pure (b.l.mark s)).lift (by decide)
  play w := w s
  law _ _ _ _ ok := (ok s).change (by simp [Step.price,Step.lift,Step.pure,Dist.point])

end Reservation

/-- A pool of blocks may contain both current candidates and
previous merges whose entire subtrees have become ineligible.
Each component has its own comparison driver. -/
structure Fleet where
  k : ℕ
  n : ℕ
  v : ℕ
  h : ℕ
  I : Type
  band : I → Band
  equal : ∀ i, (band i).k = k
  exactSize : ∀ i, (band i).n = n
  visits : ∀ i, (band i).v ≤ v
  finish : ∀ i, (band i).h ≤ h
  hk : 5 ≤ k
  hn : 1 < n
  nk : n = 2^(k+1)-1

namespace Fleet
variable (F : Fleet)


abbrev Row := Σ i, Reservation (F.band i)
abbrev RowState := Σ i, (F.band i).a.S ⊕ Reservation (F.band i)

def charge (b : Bool) (t : F.RowState) : Step (Empty ⊕ F.RowState) (F.v+3+1) :=
  match t with
  | ⟨i,.inl x⟩ =>
    ((((F.band i).a.machine (F.band i).e).run b x).map
      (fun y => .inr ⟨i,.inl y⟩)).lift (by have := F.visits i; omega)
  | ⟨i,.inr x⟩ =>
    ((x.actions.bind (((F.band i).a.machine (F.band i).e).run b)).map
      (fun y => .inr ⟨i,.inl y⟩)).lift (by have := F.visits i; omega)

def final : Empty ⊕ F.RowState → ℝ
  | .inl x => x.elim
  | .inr ⟨i,.inl x⟩ => (F.band i).a.finish x
  | .inr ⟨i,.inr x⟩ => (F.band i).a.finish ((F.band i).l.mark x.start)

def level : Level F.n (F.v+3) F.h 0 where
  Known := Empty
  Other := F.RowState
  Pending := Empty
  J _ := Empty.elim
  K _ := Empty.elim
  H _ := F.charge true
  L _ z := (F.charge false z).map Sum.inl
  pendingH _ := Empty.elim
  clear _ := Empty.elim
  finish := F.final
  complete := by
    rintro (x|⟨i,x|x⟩)
    · exact x.elim
    · have h := (F.band i).a.complete x
      exact ⟨h.1,h.2.trans (by exact_mod_cast F.finish i)⟩
    · have h := (F.band i).a.complete ((F.band i).l.mark x.start)
      exact ⟨h.1,h.2.trans (by exact_mod_cast F.finish i)⟩

theorem clear : IsEmpty F.level.Pending := ⟨Empty.elim⟩

/-- The token distinguishes first calls from later calls, which
return a state without any scheduled preparation. -/
abbrev Token := Σ i, (F.band i).l.S ⊕ Reservation (F.band i)

def raw : F.Token → F.RowState
  | ⟨i,.inl s⟩ => ⟨i,.inl ((F.band i).l.mark s)⟩
  | ⟨i,.inr f⟩ => ⟨i,.inr f⟩

def body : F.Token → Forest
  | ⟨i,.inl s⟩ => (F.band i).l.body s
  | ⟨i,.inr f⟩ => (F.band i).l.body f.start

def layout : Layout F.level where
  K := Empty
  O := F.Token
  known := Empty.elim
  other := F.raw
  rest := Empty.elim
  bare := F.body
  ksize := fun z => Empty.elim z
  osize := by
    rintro ⟨i,s|f⟩
    · exact ((F.band i).l.body_size s).trans (F.exactSize i)
    · exact ((F.band i).l.body_size f.start).trans (F.exactSize i)

def basic (i : F.I) (s : (F.band i).l.S) : F.layout.S :=
  .inr ⟨i,.inl s⟩

def driver : F.layout.Driver where
  fill := fun _ _ x => Empty.elim x
  plain x r t u w :=
    match (t : F.Token) with
    | ⟨i,.inl z⟩ => (F.band i).l.visit (F.band i).d x r z
        (fun s => u (F.basic i s)) (fun g => w (g.1,F.basic i g.2))
    | ⟨i,.inr f⟩ => f.play fun z => (F.band i).l.visit (F.band i).d x r z
        (fun s => u (F.basic i s)) (fun g => w (g.1,F.basic i g.2))

end Fleet
end
end HeapBounds.Upper
