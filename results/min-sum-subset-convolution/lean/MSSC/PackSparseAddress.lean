import MSSC.PackSparseRun

/-! Every probe address is recomputed from the task parameters.
Neither a pointer table nor the temporary bank registers are needed. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank

variable {I : Type} {S : Scope I} {a b c K J digit : Nat}
    (Z : CyclicBank.Plan a b c K J digit) {f : I → Task a b}

structure Header (S : Scope I) (f : I → Task a b) : Prop where
  count : Reads S (fun i => (f i).m)
  low : Reads S (fun i => (f i).d)
  high : Reads S (fun i => (f i).e)
  base : Reads S (fun i => (f i).base)
  small : Poly S.n (fun i => depth (f i))

theorem Supply.header (g : Supply S f) : Header S f :=
  ⟨g.count,g.low,g.high,g.base,g.small⟩

theorem Header.extend {U : Type} {D : Scope U} {q : U → I}
    (g : Header S f) (ctx : Extends S D q) : Header D (fun j => f (q j)) := by
  obtain ⟨d,cap⟩ := g.small
  exact ⟨g.count.grow ctx,g.low.grow ctx,g.high.grow ctx,g.base.grow ctx,
    d,fun j => by rw [ctx.size]; exact cap _⟩

theorem Header.E (g : Header S f) : Reads S (fun i => (f i).E) := g.low.add g.high
theorem Header.width (g : Header S f) : Poly S.n (fun i => (f i).E) :=
  g.small.le fun _ => by unfold depth;omega

theorem Header.volume (g : Header S f) : Reads S (fun i => (f i).V) :=
  ((Reads.const _ 2).power g.E g.width).congr fun _ => (Task.volume _).symm

theorem Header.location (g : Header S f) : Reads S (fun i => row Z (f i)) := by
  have e := (g.E.div (.const _ digit)).add (.const _ 1)
  have he := (g.width.le (b:=fun i => (f i).E/digit) (fun i => Nat.div_le_self ..)).add
    (.const _ 1)
  have side := (Reads.const _ (Cyclic.size (2^digit))).power e he
  have ptr := g.base.add ((Reads.const _ 8).mul side)
  have groups := (g.count.div (.const _ K)).add (.const _ 1)
  have small : Poly S.n (fun i => (f i).m/K+1) :=
    g.small.le fun i => by have := Nat.div_le_self (f i).m K; unfold depth;omega
  have volume := (Reads.const _ (max (a^K) (max (b^K) (max (c^K) Z.plan.length)))).power
    groups small
  apply (ptr.add ((Reads.const _ 2).mul (g.volume.mul volume))).congr
  intro i
  unfold row CollectK.bank RingK.origin FoldK.block Cyclic.depth FuseK.needed FuseK.capacity
    SliceK.volume
  simp only [Nat.zero_mul,Nat.pow_zero,Nat.mul_one,(f i).volume,Nat.log2_two_pow]

theorem Header.address_read (g : Header S f) {z : ∀ i, Suffix.Record c (f i).m}
    (fields : Fields S (fun i => (f i).m) z) :
    Reads S (fun i => address Z (f i) (z i).1 (z i).2.1 (z i).2.2.1) := by
  have t := fields.triple Z.hk Z.c₀ g.count g.low (g.width.le fun _ => Nat.le_add_right ..)
  have dst := (t.slot.mul g.volume).add (t.key.mod g.volume).toNat
  exact (g.location Z).add dst

end MSSC.Edition2.Sparse
