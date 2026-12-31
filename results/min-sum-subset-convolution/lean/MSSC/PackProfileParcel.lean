import MSSC.PackProfileSheet

/-! Select an order, a rank and a row batch directly from a sorted
histogram. The finite recipe and all fixed block data belong to F.
Only the seven counters vary. -/
namespace MSSC.Edition2.Profile.Fixed
noncomputable section
open MSSC.Edition2.Dense

variable {D : Design} {c digit k : ℕ} {F : Fixed D c digit}

structure Batch (F : Fixed D c digit) (k : ℕ) where
  i : ℕ
  l : ℕ
  j : ℕ
  hi : i ≤ l
  hl : l ≤ j
  hn : 0 < i+l+j
  large : (F.sample i l j hi hl hn).height k ^ 2 ≤ i+l+j
  order : ℕ
  width : ℕ
  le : width ≤ (F.sample i l j hi hl hn).t
  second : ℕ
  bound : second < 2^(F.sample i l j hi hl hn).m
  weight : ones (F.sample i l j hi hl hn).m second = (F.sample i l j hi hl hn).J
  start : ℕ
  inside : start < ((F.sample i l j hi hl hn).frame width second).chunks
    ((F.sample i l j hi hl hn).b*F.base.saved)

namespace Batch
variable (b : Batch F k)

def profile := F.sample b.i b.l b.j b.hi b.hl b.hn
def deck := b.profile.menu b.large
def slots := b.deck.select b.order
def task : Dense.Parcel F.base.sheet :=
  b.profile.parcel b.slots (b.profile.menu_valid b.large b.order) b.width b.second b.bound
    b.weight b.start b.inside

theorem length : b.task.v.n = b.profile.n := b.profile.full_length

variable {I : Type} {S : Scope I} {v : I → Batch F k}

structure Input (S : Scope I) (v : I → Batch F k) : Prop where
  i : Reads S (fun x => (v x).i)
  l : Reads S (fun x => (v x).l)
  j : Reads S (fun x => (v x).j)
  order : Reads S (fun x => (v x).order)
  width : Reads S (fun x => (v x).width)
  second : Reads S (fun x => (v x).second)
  start : Reads S (fun x => (v x).start)
  N : Poly S.n (fun x => (v x).profile.n)

namespace Input
variable (h : Input S v)
include h

theorem view {J : Type} {T : Scope J} {q : J → I} (ctx : View S T q) :
    Input T (fun y => v (q y)) :=
  ⟨h.i.view ctx,h.l.view ctx,h.j.view ctx,h.order.view ctx,h.width.view ctx,
    h.second.view ctx,h.start.view ctx,h.N.view ctx⟩

theorem matrix :
    Scan S (fun x => ↑(v x).profile.code)
      (fun x => price D F.base.N (v x).i (v x).l (v x).j) :=
  address_program D F.base.hd F.base.N h.i h.l h.j h.N

theorem parcel (code : Reads S (fun x => (v x).profile.code)) :
    Parcel.Input S (fun x => (v x).task) := by
  have sel := Sample.menu_program (v:=fun x => (v x).profile) (N:=F.base.N) (K:=k)
    (fun _ => rfl) h.i h.l h.j h.N (fun x => (v x).large)
  obtain ⟨X,Y,Z,_,_,E⟩ := coordinates
  obtain ⟨a,b,c,_,_,copies,_⟩ := fields D F.base.N h.i h.l h.j
  have x := rounded D X h.i h.l h.j
  have y := rounded D Y h.i h.l h.j
  have z := rounded D Z h.i h.l h.j
  have t : Poly S.n (fun x => (v x).width) :=
    h.N.le fun i => ((v i).le.trans (v i).profile.safe.1).trans (Nat.min_le_left ..)
  exact ⟨⟨(a.add b).add c,a,x,y,(x.add y).add z,rounded D E h.i h.l h.j,copies,code,
    h.width,sel.select h.order,h.N.le fun _ => Nat.min_le_left ..,t⟩,h.second,
    copies.mul (.const _ F.base.saved),h.start⟩

end Input
end Batch
end
end MSSC.Edition2.Profile.Fixed
