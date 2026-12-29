import HeapBounds.Products

/-! The profile of a price on all four types of 63-key states. Every
entry is indexed by the original price function on the entire state. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary Closing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Separate

variable {A B : Type} {f g : A → B → ℝ}

def change (s : Separate f) (h : ∀ x y, f x y = g x y) : Separate g :=
  ⟨s.raw,fun x y => (s.ok x y).trans (h x y)⟩

def fair (s : Separate f) (t : Separate g) := mix 2 (by decide) s t

def const {v : ℝ} (r : Value v) : Separate (fun (_ : A) (_ : B) => v) :=
  left (fun _ => r)

end Separate

abbrev S31 := thirtyOne.S
abbrev K31 := thirtyOne.Known
abbrev P31 := thirtyOne.Pending

def known (x y : S31) : layer5.S := .inl (.d x y)
def sideE (b : Bool) (x : K31) (y : S31) : layer5.S := .inl (.e b x y)
def loose (x y : S31) : layer5.S := .inr (.u x y)
def owed (x : P31) (y : S31) : layer5.S := .inr (.q x y)

structure Profile (f : layer5.S → ℝ) where
  d : Separate (fun x y => f (known x y))
  a : Separate (fun x y => f (sideE false x y))
  b : Separate (fun x y => f (sideE true x y))
  u : Separate (fun x y => f (loose x y))
  q : Separate (fun x y => f (owed x y))

namespace Profile
open Separate
variable {f g : layer5.S → ℝ}

def adjust (s : Profile f) (h : ∀ x, f x = g x) : Profile g where
  d := s.d.change (fun _ _ => h _)
  a := s.a.change (fun _ _ => h _)
  b := s.b.change (fun _ _ => h _)
  u := s.u.change (fun _ _ => h _)
  q := s.q.change (fun _ _ => h _)

def last : Profile layer5.finish where
  d := (left bottom.endFee).add (left bottom.endFee).flip
  a := (left (fun x => bottom.endFee (.inl x))).add (left bottom.endFee).flip
  b := (left (fun x => bottom.endFee (.inl x))).add (left bottom.endFee).flip
  u := (left bottom.endFee).add (left bottom.endFee).flip
  q := (left (fun x => (bottom.clearFee true x).plus
    (Value.mean (level31.clear true x) bottom.endFee))).add (left bottom.endFee).flip

def back (s : Profile f) :
    Separate (fun z y => f (thirtyOne.returned y z)) :=
  (s.u.either s.q).change (by intro z y; cases z <;> rfl)

def dj (s : Profile f) : Separate (fun x y =>
    (unsealed.J true (.d x y)).out.eval fun z => f (.inl z)) :=
  s.d.draw (level31.high true)

def dk (s : Profile f) : Separate (fun x y =>
    (unsealed.K true (.d x y)).out.eval f) :=
  s.back.draw (level31.low true)

def aj (s : Profile f) : Separate (fun x y =>
    (unsealed.J true (.e false x y)).out.eval fun z => f (.inl z)) :=
  s.a.draw (level31.J true)

def bj (s : Profile f) : Separate (fun x y =>
    (unsealed.J true (.e true x y)).out.eval fun z => f (.inl z)) :=
  s.b.draw (level31.J true)

def ak (s : Profile f) : Separate (fun x y =>
    (unsealed.K true (.e false x y)).out.eval f) :=
  mix 62 (by decide) s.aj (s.d.draw (level31.K true))

def bk (s : Profile f) : Separate (fun x y =>
    (unsealed.K true (.e true x y)).out.eval f) :=
  mix 62 (by decide) s.bj (mix 31 (by decide)
    ((s.d.flip.map Sum.inl).draw (level31.J true)) (s.d.flip.draw (level31.K true)))

def ordinary (s : Profile f) :
    Separate (fun x y => (unsealed.vacant true (.d x y)).out.eval f) :=
  mix 63 (by decide) s.dj s.dk

def first (s : Profile f) :
    Separate (fun x y => (unsealed.vacant true (.e false x y)).out.eval f) :=
  mix 63 (by decide) s.aj s.ak

def second (s : Profile f) :
    Separate (fun x y => (unsealed.vacant true (.e true x y)).out.eval f) :=
  mix 63 (by decide) s.bj s.bk

end Profile
end
end HeapBounds.Truncation.Concrete.Count
