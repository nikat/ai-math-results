import MSSC.PackDispatchCostWidths
import MSSC.PackRoundReads

/-! A sorted histogram, its address matrix and one permutation give
the complete input to a dispatch at every round. -/
namespace MSSC.Edition2.Profile.Fixed
noncomputable section
open Combinations

variable {D : Design} {c digit : ℕ} {F : Fixed D c digit}

structure Order (F : Fixed D c digit) where
  i : ℕ
  l : ℕ
  j : ℕ
  hi : i ≤ l
  hl : l ≤ j
  hn : 0 < i+l+j
  slots : List ℕ
  ok : (List.range (i+l+j)).Perm slots

namespace Order
variable (v : Order F)

def profile := F.sample v.i v.l v.j v.hi v.hl v.hn

def ofSample (F : Fixed D c digit) (s : Sample D) (_same : s.N = F.base.N)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots) : Order F :=
  ⟨s.i,s.l,s.j,s.hi,s.hl,s.hn,slots,ok⟩

theorem profile_ofSample (F : Fixed D c digit) (s : Sample D) (same : s.N = F.base.N)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots) :
    (ofSample F s same slots ok).profile = s := by
  obtain ⟨N,i,l,j,hd,hi,hl,hn,hN⟩ := s
  change N = F.base.N at same
  subst N
  rfl

def tau (r : ℕ) := Rounds.tau v.profile.n v.profile.K v.profile.t r

def dispatch (r : ℕ) : Dense.Dispatch F.base.sheet :=
  v.profile.dispatch v.slots v.ok (v.tau r)

def cells := Masks.Cell.count v.profile.m v.profile.I v.profile.J *
  F.base.sheet.cells^v.profile.b * v.profile.S

theorem length (r : ℕ) : (v.dispatch r).v.n = v.profile.n := v.profile.full_length

theorem cellCount (r : ℕ) : (v.dispatch r).v.cellCount = v.cells := rfl

theorem cuts (r : ℕ) : (v.dispatch r).v.cutCount = v.profile.K :=
  v.profile.dispatch_cuts v.slots v.ok _

variable {I U : Type} {S : Scope I} {T : Scope U} {q : U → I} {v : I → Order F}

structure Input (S : Scope I) (v : I → Order F) : Prop where
  i : Reads S (fun x => (v x).i)
  l : Reads S (fun x => (v x).l)
  j : Reads S (fun x => (v x).j)
  N : Poly S.n (fun x => (v x).profile.n)
  slots : VectorRead S (fun x => (v x).slots)
  code : Reads S (fun x => (v x).profile.code)

namespace Input
variable (h : Input S v)
include h

theorem grow (ctx : Extends S T q) : Input T (fun y => v (q y)) :=
  ⟨h.i.grow ctx,h.l.grow ctx,h.j.grow ctx,h.N.grow ctx,h.slots.grow ctx,h.code.grow ctx⟩

theorem view (ctx : View S T q) : Input T (fun y => v (q y)) := h.grow ctx.extendsTo

theorem n : Reads S (fun x => (v x).profile.n) := (h.i.add h.l).add h.j

theorem masks : Reads S (fun x => 2^(v x).profile.n) := (Reads.const _ 2).power h.n h.N

theorem b : Reads S (fun x => (v x).profile.b) := (fields D F.base.N h.i h.l h.j).2.2.2.2.2.1

theorem B : Poly S.n (fun x => (v x).profile.b) := h.N.le fun _ => Nat.min_le_left ..

theorem J : Reads S (fun x => (v x).profile.J) := (fields D F.base.N h.i h.l h.j).2.1

omit h in
theorem phi (_h : Input S v) : Reads S (fun x => (v x).profile.phi) := by
  exact Reads.const S F.base.phi

theorem K : Reads S (fun x => (v x).profile.K) := by
  obtain ⟨X,Y,_,_,_,_⟩ := coordinates
  have x := rounded D X h.i h.l h.j
  have y := rounded D Y h.i h.l h.j
  have cap : Poly S.n (fun a => (v a).profile.X+(v a).profile.Y) :=
    h.N.le fun a => by have := (v a).profile.counts; omega
  exact (read_ways (x.add y) x cap).mul ((Reads.const S F.base.right).power h.b h.B)

theorem suffix : Reads S (fun x => (v x).profile.S) := by
  obtain ⟨X,Y,Z,_,_,_⟩ := coordinates
  have xy := (rounded D X h.i h.l h.j).add (rounded D Y h.i h.l h.j)
  have cap : Poly S.n (fun a => (v a).profile.X+(v a).profile.Y+(v a).profile.W) :=
    h.N.le fun a => by have := (v a).profile.counts; omega
  exact read_ways (xy.add (rounded D Z h.i h.l h.j)) xy cap

theorem C : Reads S (fun x => (v x).profile.C) := by
  obtain ⟨x,y,z,_,_,_,_⟩ := fields D F.base.N h.i h.l h.j
  have cap : Poly S.n (fun a => (v a).profile.I+(v a).profile.J+(v a).profile.Z) :=
    h.N.le fun a => by have := (v a).profile.counts; omega
  have small : Poly S.n (fun a => (v a).profile.J+(v a).profile.Z) :=
    cap.le fun a => by omega
  have pre := (read_ways ((x.add y).add z) x cap).mul (read_ways (y.add z) z small)
  exact (pre.mul ((Reads.const S F.base.left).power h.b h.B)).mul h.suffix

theorem t : Reads S (fun x => (v x).profile.t) := by
  obtain ⟨a,_,z,_,_,_,w⟩ := fields D F.base.N h.i h.l h.j
  exact (w.min (a.add z)).min (Rounds.read_log h.n h.N h.K fun x => (v x).profile.K_log2_le)

theorem cells : Reads S (fun x => (v x).cells) := by
  obtain ⟨x,y,z,_,_,_,_⟩ := fields D F.base.N h.i h.l h.j
  have cap : Poly S.n (fun a => (v a).profile.I+(v a).profile.J+(v a).profile.Z) :=
    h.N.le fun a => by have := (v a).profile.counts; omega
  let m := (x.add y).add z
  have count := (read_ways m y cap).mul (read_ways (m.sub y) x (cap.le fun _ => Nat.sub_le ..))
  exact (count.mul ((Reads.const S F.base.sheet.cells).power h.b h.B)).mul h.suffix

theorem jMax : Reads S (fun x => Rounds.jMax (v x).profile.n (v x).profile.K) :=
  Rounds.read_jMax h.n h.N h.K fun x => (v x).profile.K_log2_le

variable {r : I → ℕ}

theorem tau (round : Reads S r) : Reads S (fun x => (v x).tau (r x)) :=
  Rounds.read_tau h.n h.N h.K (fun x => (v x).profile.K_log2_le) h.t round

theorem e (round : Reads S r) : Reads S (fun x => Rounds.e (v x).profile.n (r x)) :=
  Rounds.read_e h.n h.N round

theorem dispatchAt (round : Reads S r) : Dense.Dispatch.Input S (fun x => (v x).dispatch (r x)) := by
  obtain ⟨X,Y,Z,_,_,E⟩ := coordinates
  obtain ⟨a,b,c,_,_,copies,_⟩ := fields D F.base.N h.i h.l h.j
  have x := rounded D X h.i h.l h.j
  have y := rounded D Y h.i h.l h.j
  have z := rounded D Z h.i h.l h.j
  have u : Poly S.n (fun x => (v x).tau (r x)) :=
    h.N.le fun i => ((Rounds.tau_le _ _ _ _).trans (v i).profile.safe.1).trans (Nat.min_le_left ..)
  exact ⟨⟨(a.add b).add c,a,x,y,(x.add y).add z,rounded D E h.i h.l h.j,copies,h.code,
    h.tau round,h.slots,h.B,u⟩,b,copies.mul (.const _ F.base.saved)⟩

theorem dispatch (round : Reads S r)
    (_step : ∀ x, r x ≤ Rounds.jMax (v x).profile.n (v x).profile.K) :
    Dense.Dispatch.Input S (fun x => (v x).dispatch (r x)) := h.dispatchAt round

end Input
end Order
end
end MSSC.Edition2.Profile.Fixed
