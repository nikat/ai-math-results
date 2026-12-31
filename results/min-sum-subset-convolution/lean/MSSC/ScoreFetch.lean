import MSSC.ShiftStage
import MSSC.ScoreRead

/-! Select a stage, clear the running key total, and execute the
complete moving count while preserving the selected capacity. -/
namespace MSSC.RAM.Flow.ScoreK
open Covering Covering.Tier

variable {n β k q Q a b d j C H W : Nat} {f g h : Table n} {m : Mem}

private def clearTotal : Cmd :=
  .seq (.op (.add 11 49 3))
  (.seq (.op (.add 11 11 3)) (.op (.store 11 2)))

private theorem clearTotal_eval (base : m 49 = d) (zero : m 2 = 0) (one : m 3 = 1)
    (lo : 80 ≤ d) (last : Addr H W (d+2)) :
    ∃ t, Eval H W clearTotal m t 3 ∧ t (d+2) = 0 ∧
      (∀ i, i ≠ 11 → i ≠ d+2 → t i = m i) := by
  have r₃ := last.down (j:=3) (by omega)
  have r₁₁ := last.down (j:=11) (by omega)
  let u := write m 11 (d+1 : Nat)
  let v := write u 11 (d+2 : Nat)
  have e₁ := Eval.binary .add (m:=m) r₁₁ (last.down (j:=49) (by omega)) r₃
    (last.down (j:=d+1) (by omega)).data (by simp [Bin.apply,base,one])
  have e₂ := Eval.binary .add (m:=u) r₁₁ r₁₁ r₃ last.data
    (by simp [Bin.apply,u,write,one] <;> omega)
  have e₃ := Eval.store (m:=v) r₁₁ (last.down (j:=2) (by omega)) last
    (last.down (j:=0) (by omega)).data (write_same ..) (by simp [v,u,write,zero])
  refine ⟨_,e₁.seq (e₂.seq e₃),write_same ..,?_⟩
  intro i ne away
  simp [v,u,write,ne,away]

def fetch (j : Nat) := Cmd.seq (readMap j) (.seq clearTotal ShiftK.command)

variable (s : Plan n)

theorem fetch_eval (sh : ShiftK.Shared s β k q Q f g h m d) (zero : m 2 = 0) (one : m 3 = 1)
    (src : params m d j a s.D.bits b C) (room : 80+offset j+3 ≤ d)
    (read : QuotaK.Tape m a (ShiftK.basis s.D)) (hc : Data W (C : Int))
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : s.D.bits+2*n+2 ≤ W)
    (lo : 135*2^n ≤ a) (mid : a+s.D.bits ≤ b) (sep : b+2^s.D.bits ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l, l ≤ 12+ShiftK.cost s (AxisK.digits n β q) ∧ Eval H W (fetch j) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(ShiftK.answer s β k Q f g h) ∧ t 55 = C ∧
      (∀ i, ShiftK.saved s b d i → i ≠ 55 → t i = m i) := by
  have pow := Nat.two_pow_pos n
  have gap := Nat.two_pow_pos s.D.bits
  have high := KeyK.within_eq (s:=s) (d:=d)
  have last := far.down (j:=d) (by omega)
  obtain ⟨u,init,ptr,len,dst,cap,fr⟩ :=
    readMap_eval sh.ptr one src room last (last.down (by omega)).data
      (last.down (by omega)).data (last.down (by omega)).data hc
  have before (i : Nat) (hi : i = 49 ∨ i = 2 ∨ i = 3) :=
    fr i (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,clear,empty,keep⟩ :=
    clearTotal_eval ((before _ (by decide)).trans sh.ptr) ((before _ (by decide)).trans zero)
      ((before _ (by decide)).trans one) (by omega) (far.down (by omega))
  have same (i : Nat) (ok : QuotaK.retained i) (ne : i ≠ 55) (off : i ≠ d+2) : v i = m i := by
    unfold QuotaK.retained at ok
    exact (keep i (by omega) off).trans (fr i (by omega) (by omega) (by omega) (by omega) ne)
  have compact : ShiftK.Compact s v a b d := by
    refine ⟨(same 49 (by decide) (by decide) (by omega)).trans sh.ptr,
      (keep 24 (by decide) (by omega)).trans ptr,(keep 25 (by decide) (by omega)).trans len,
      (keep 28 (by decide) (by omega)).trans dst,QuotaK.tape_congr read ?_,?_⟩
    · intro i hi top
      rw [ShiftK.basis_length] at top
      exact same i (by unfold QuotaK.retained; omega) (by omega) (by omega)
    · rw [ShiftK.dataWords,QuotaK.Tape,QuotaK.Tape,ShiftK.tape_append_iff,
        ShiftK.encoding_length,ShapeK.span_tp]
      refine ⟨(same _ (by unfold QuotaK.retained; omega) (by omega) (by omega)).trans sh.num,
        empty,QuotaK.tape_congr (ShiftK.encoding_iff.mpr sh.first) ?_,
        QuotaK.tape_congr (ShiftK.encoding_iff.mpr sh.second) ?_⟩
      · intro i hi _
        exact same i (by unfold QuotaK.retained; omega) (by omega) (by omega)
      · intro i hi _
        exact same i (by unfold QuotaK.retained; omega) (by omega) (by omega)
  have prepared := sh.prepared.transfer (t:=v) (fun i hi =>
    same i (by unfold QuotaK.retained; omega) (by omega) (by omega))
  have modulus := (same 46 (by decide) (by decide) (by omega)).trans sh.modulus
  obtain ⟨t,l,time,run,z,o,out,_,save⟩ :=
    ShiftK.command_eval s compact prepared modulus hk pos fits bits width lo mid sep far
  refine ⟨_,_,by omega,init.seq (clear.seq run),z,o,out,?_,?_⟩
  · have safe : ShiftK.saved s b d 55 := by
      unfold ShiftK.saved ShiftK.stable KeyK.kept QuotaK.retained
      omega
    exact (save 55 safe).trans ((keep 55 (by decide) (by omega)).trans cap)
  · intro i hi ne
    exact (save i hi).trans (same i hi.1.1.1 ne (by unfold ShiftK.saved ShiftK.stable at hi; omega))

end MSSC.RAM.Flow.ScoreK
