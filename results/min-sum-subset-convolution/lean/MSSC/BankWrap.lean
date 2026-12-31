import MSSC.BankBounds
import MSSC.BankSave
import MSSC.BankRestore
import MSSC.BankSize

/-! Preserve the registers used for dense readout across an arbitrary
kernel with the histogram calling convention. -/
namespace MSSC.RAM.Flow.BankK
open Kron RingK FoldK

variable {H W x V n u : Nat} {m t v : Mem}

variable {p q s r k l : Nat} (F : Factor p q s r) {c : Cmd}

def wrap (u : Nat) (c : Cmd) :=
  Cmd.seq (.seq save c) (.seq (recompute u F) restore)

def Protected (x : Nat) (v m : Mem) :=
  ∀ j, j ≠ 11 → j < x-7 ∨ x ≤ j → m j = v j

def Outside (x last : Nat) (v t : Mem) :=
  ∀ j, kept j → j < x-7 ∨ last ≤ j → t j = v j

theorem wrap_eval {P : Mem → Prop} {extra : Nat}
    (one : v 3 = 1) (fit : Fit W v) (power : v 29 = n)
    (base : v 49 = x) (modulus : v 46 = V) (start : 87 ≤ x)
    (last : Addr H W (origin x u V+8*span p q s r n V))
    (pos : 0 < V) (digit : 0 < u) (rank : 0 < r)
    (fits : V ≤ 2^k) (dim : Cyclic.size (2^u) ≤ 2^k)
    (bits : sizeWidth k F.widthConstant n ≤ W)
    (kernel : ∀ m, Protected x v m → ∃ t d, d+extra ≤ l ∧ Eval H W c m t d ∧
      (∀ j, sizeSafe j → j < x ∨ origin x u V+8*span p q s r n V ≤ j → t j = m j) ∧
      (∀ w, (∀ j, 80 ≤ j → w j = t j) → P w)) :
    ∃ t d, d+extra ≤ l + sizeCost k n + 42 ∧ Eval H W (wrap F u c) v t d ∧ P t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 29 = ↑(origin x u V+2*span p q s r n V : Nat) ∧
      Outside x (origin x u V+8*span p q s r n V) v t := by
  have far : Addr H W x := last.down (by unfold origin; omega)
  obtain ⟨m,store,rd,fr⟩ := save_eval base one fit start far
  obtain ⟨a,d,bound,run,hold,out⟩ := kernel m fr
  have loc : Saved v a x := rd.change (fun j hj top =>
    hold j (by unfold sizeSafe; omega) (.inl top)) start
  have low (j : Nat) (hj : sizeSafe j) (hi : j ≤ 63) : a j = v j := by
    refine (hold j hj (.inl (by omega))).trans (fr j ?_ (.inl (by omega)))
    unfold sizeSafe at hj
    omega
  have ptr := (low 49 (by decide) (by decide)).trans base
  obtain ⟨b,e,le,size,z,o,bank,keep⟩ := recompute_eval F loc fit power ptr
    ((low 46 (by decide) (by decide)).trans modulus) start last pos digit rank fits dim bits
  have info : Saved v b x := loc.change (fun j hj _ => keep j (by unfold sizeSafe; omega)) start
  obtain ⟨t,done,answer,regs,same⟩ := restore_eval
    ((keep 49 (by decide)).trans ptr) o z bank info fit (last.down (by omega)) start far
  have keepAt (j : Nat) (hj : sizeSafe j) : t j = a j := by
    refine Eq.trans ?_ (keep j hj)
    unfold sizeSafe at hj
    exact same j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨t,_,?_,(store.seq run).seq (size.seq done),
    out t (fun j hj => keepAt j (by unfold sizeSafe; omega)),?_,?_,answer,?_⟩
  · omega
  · exact (same 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans z
  · exact (same 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans o
  · intro j hj away
    unfold kept at hj
    by_cases h : j = 24 ∨ j = 25 ∨ j = 32 ∨ 40 ≤ j ∧ j ≤ 42
    · exact regs _ h
    have good : sizeSafe j := by unfold sizeSafe; omega
    exact (keepAt j good).trans ((hold j good (by omega)).trans
      (fr j (by omega) (by unfold origin at away; omega)))

end MSSC.RAM.Flow.BankK
