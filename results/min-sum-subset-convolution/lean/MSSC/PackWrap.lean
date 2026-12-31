import MSSC.PackReload

/-! Wrap a fixed kernel with bank initialization and exact normalization,
restoring all live request registers. The additional step count is
at most 2*sizeCost k n + 12*span + 4*n + 66. The old space charge
already reserves eight spans, so a factor of three suffices overall. -/
namespace MSSC.RAM.Flow.NormalizeK
open Kron RingK FoldK BankK

variable {H W x V n u a p q s r k l : Nat} {v : Mem} (F : Factor p q s r) {c : Cmd}

def wrap (u a : Nat) (c : Cmd) :=
  Cmd.seq (.seq (.seq save (.seq (reloadBank u F) prepare)) c)
    (.seq (reloadBank u F) (.seq (normalize a) BankK.restore))

def holds (x last : Nat) (v m : Mem) :=
  ∀ j, sizeSafe j → j < x-7 ∨ last ≤ j → m j = v j

theorem wrap_eval {P : Mem → Prop} {extra : Nat}
    (one : v 3 = 1) (fit : Fit W v) (power : v 29 = n)
    (base : v 49 = x) (modulus : v 46 = V) (start : 87 ≤ x)
    (last : Addr H W (origin x u V+8*span p q s r n V))
    (pos : 0 < V) (digit : 0 < u) (rank : 0 < r)
    (fits : V ≤ 2^k) (dim : Cyclic.size (2^u) ≤ 2^k)
    (bits : sizeWidth k F.widthConstant n ≤ W)
    (pn : 0 < n) (scaleBits : a*n+n+2 ≤ W)
    (reserve : 8*span p q s r n V ≤ extra)
    (kernel : ∀ m, holds x (origin x u V+8*span p q s r n V) v m → m 29 = n →
      ∃ t d, d+extra ≤ l ∧ Eval H W c m t d ∧
      (∀ j, sizeSafe j → j < x ∨ origin x u V+8*span p q s r n V ≤ j → t j = m j) ∧
      (∀ w, (∀ i, i < span p q s r n V → w (origin x u V+2*span p q s r n V+i) =
        t (origin x u V+2*span p q s r n V+i)/(2:Int)^(a*n)) → P w)) :
    ∃ t d, d+extra ≤ 3*(l + sizeCost k n + 42) ∧ Eval H W (wrap F u a c) v t d ∧ P t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 29 = ↑(origin x u V+2*span p q s r n V : Nat) ∧
      Outside x (origin x u V+8*span p q s r n V) v t := by
  let N := span p q s r n V
  let y := origin x u V+2*N
  have lo : x ≤ origin x u V := Nat.le_add_right ..
  have far : Addr H W x := last.down (by omega)
  have hi : Addr H W (y+N) := last.down (by unfold y N; omega)
  have ylo : x ≤ y := by unfold y; omega
  obtain ⟨m,store,rd,fr⟩ := save_eval base one fit start far
  obtain ⟨b,d,bcost,init,bz,bo,bank,len,num,frame⟩ :=
    reloadBank_eval F rd fit power ((fr 49 (by decide) (.inl (by omega))).trans base)
      ((fr 46 (by decide) (.inl (by omega))).trans modulus) start last pos digit rank fits dim bits
  obtain ⟨w,clear,zero,saved⟩ := prepare_eval bz bo bank len (by omega) hi
  have read (j : Nat) (hj : sizeSafe j) (away : j < x ∨ origin x u V+8*N ≤ j) : w j = m j := by
    unfold sizeSafe at hj
    exact (saved j (by omega) (by omega) (by unfold N at away; omega)).trans (frame j hj)
  have stable : holds x (origin x u V+8*N) v w := by
    intro j hj away
    refine (read j hj (by omega)).trans (fr j ?_ (by omega))
    unfold sizeSafe at hj
    omega
  have nw : w 29 = n := (saved 29 (by decide) (by decide) (.inl (by omega))).trans num
  obtain ⟨g,h,bound,run,hold,out⟩ := kernel w stable nw
  have loc : Saved v g x := rd.change (fun j hj top => by
    have safe : sizeSafe j := by unfold sizeSafe; omega
    exact (hold j safe (.inl top)).trans (read j safe (.inl top))) start
  have low (j : Nat) (hj : sizeSafe j) (le : j ≤ 63) : g j = v j :=
    (hold j hj (.inl (by omega))).trans (stable j hj (.inl (by omega)))
  have ptr := (low 49 (by decide) (by decide)).trans base
  obtain ⟨b',e,le,size,z,o,addr,cnt,pow,keep⟩ := reloadBank_eval F loc fit power ptr
    ((low 46 (by decide) (by decide)).trans modulus) start last pos digit rank fits dim bits
  have data (i : Nat) (lt : i < N) : Data W (b' (y+i)) :=
    size.keep_data _ (run.keep_data _ (zero i lt))
  obtain ⟨u',norm,prod,same⟩ := normalize_eval z o addr cnt pow (by omega) hi pn scaleBits data
  have sameAt (j : Nat) (hj : sizeSafe j) (away : j < x ∨ origin x u V+8*N ≤ j) : u' j = g j := by
    unfold sizeSafe at hj
    exact (same j (by unfold untouched; omega) (by unfold N at away; omega)).trans (keep j hj)
  have info : Saved v u' x := loc.change (fun j hj top => sameAt j (by unfold sizeSafe; omega)
    (.inl top)) start
  have final (j : Nat) (hj : j=2 ∨ j=3 ∨ j=27) := same j (by unfold untouched; omega) (.inl (by omega))
  have unit := (final 3 (by decide)).trans o
  have nil := (final 2 (by decide)).trans z
  obtain ⟨t,done,answer,regs,rest⟩ := restore_eval
    ((sameAt 49 (by decide) (.inl (by omega))).trans ptr) unit nil
      ((final 27 (by decide)).trans addr) info fit (last.down (by omega)) start far
  have keepAt (j : Nat) (hj : sizeSafe j) : t j = u' j := by
    unfold sizeSafe at hj
    exact rest j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨t,_,?_,((store.seq (init.seq clear)).seq run).seq (size.seq (norm.seq done)),?_,?_,?_,answer,?_⟩
  · unfold sizeCost at bcost le ⊢
    omega
  · apply out
    intro i hi
    have safe : sizeSafe (y+i) := by unfold sizeSafe; omega
    exact (keepAt _ safe).trans ((prod i hi).trans (by rw [keep _ safe]))
  · exact (rest 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans nil
  · exact (rest 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans unit
  · intro j hj away
    unfold kept at hj
    by_cases h : j = 24 ∨ j = 25 ∨ j = 32 ∨ 40 ≤ j ∧ j ≤ 42
    · exact regs _ h
    have good : sizeSafe j := by unfold sizeSafe; omega
    exact (keepAt j good).trans ((sameAt j good (by unfold N; omega)).trans
      ((hold j good (by omega)).trans (stable j good away)))

end MSSC.RAM.Flow.NormalizeK
