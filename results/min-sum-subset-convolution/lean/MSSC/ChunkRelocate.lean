import MSSC.ChunkSpace
import MSSC.StageCopy
import MSSC.StageData

/-! Expand the space between the labels and their report header without
changing the eight fields. The original header starts immediately after
the labels and the new header starts after the chunk workspace. -/
namespace MSSC.RAM.Flow.ChunkK
open PayK

variable {n H W a M L u w r D F q offset N : Nat} {m : Mem}

theorem tags_shift (n a M L : Nat) :
    tags n a M L = reservedTags n a M L 0 + (27*L+15*2^n) := by
  rw [tags_eq]
  unfold reservedTags payTags payLabels payWeights
  omega

private def amount : Cmd :=
  .seq (.op (.literal 11 4))
  (.seq (.op (.sub 11 55 11))
  (.seq (.op (.load 11 11))
  (.seq (.op (.literal 12 27))
  (.seq (.op (.mul 11 12 11))
  (.seq (.op (.sub 12 41 40))
  (.seq (.op (.literal 13 15))
  (.seq (.op (.mul 12 13 12))
        (.op (.add 11 11 12)))))))))

private theorem amount_eval (ptr : m 55 = q) (left : m 40 = ↑(132*N : Nat))
    (right : m 41 = ↑(133*N : Nat)) (size : m (q-4) = L)
    (lo : 88 ≤ q) (last : Addr H W (q+(27*L+15*N))) :
    ∃ t, Eval H W amount m t 9 ∧ t 11 = ↑(27*L+15*N : Nat) ∧
      ∀ j, j < 11 ∨ 13 < j → t j = m j := by
  have reg (j : Nat) (hj : j ≤ 55) : Addr H W j := last.down (by omega)
  have x := reg 11 (by decide)
  have y := reg 12 (by decide)
  have z := reg 13 (by decide)
  let s₁ := write m 11 4
  let s₂ := write s₁ 11 (q-4 : Nat)
  let s₃ := write s₂ 11 L
  let s₄ := write s₃ 12 27
  let s₅ := write s₄ 11 (27*L : Nat)
  let s₆ := write s₅ 12 N
  let s₇ := write s₆ 13 15
  let s₈ := write s₇ 12 (15*N : Nat)
  have e₁ : Eval H W (.op (.literal 11 4)) m s₁ 1 :=
    .op (.literal x (reg 4 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=s₁) x (reg 55 (by decide)) x
    (last.down (j:=q-4) (by omega)).data (by simp [Bin.apply,s₁,write,ptr]; omega)
  have e₃ := Eval.load (m:=s₂) x x (last.down (j:=q-4) (by omega))
    (last.down (j:=L) (by omega)).data (write_same ..)
    (by simp [s₂,s₁,write,show q-4 ≠ 11 by omega,size])
  have e₄ : Eval H W (.op (.literal 12 27)) s₃ s₄ 1 :=
    .op (.literal y (reg 27 (by decide)).data)
  have e₅ := Eval.binary .mul (m:=s₄) x y x (last.down (j:=27*L) (by omega)).data
    (by simp [Bin.apply,s₄,s₃,write])
  have e₆ := Eval.binary .sub (m:=s₅) y (reg 41 (by decide)) (reg 40 (by decide))
    (last.down (j:=N) (by omega)).data
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,left,right]; omega)
  have e₇ : Eval H W (.op (.literal 13 15)) s₆ s₇ 1 :=
    .op (.literal z (reg 15 (by decide)).data)
  have e₈ := Eval.binary .mul (m:=s₇) y z y (last.down (j:=15*N) (by omega)).data
    (by simp [Bin.apply,s₇,s₆,write])
  have e₉ := Eval.binary .add (m:=s₈) x x y (last.down (j:=27*L+15*N) (by omega)).data
    (by simp [Bin.apply,s₈,s₇,s₆,s₅,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    write_same ..,?_⟩
  intro j hj
  simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show j ≠ 11 by omega,
    show j ≠ 12 by omega,show j ≠ 13 by omega]

private def pointers : Cmd :=
  .seq (.op (.literal 25 8))
  (.seq (.op (.sub 24 55 25))
  (.seq (.op (.add 55 55 11))
        (.op (.sub 28 55 25))))

private theorem pointers_eval (ptr : m 55 = q) (delta : m 11 = offset)
    (lo : 88 ≤ q) (last : Addr H W (q+offset)) :
    ∃ t, Eval H W pointers m t 4 ∧ t 24 = ↑(q-8 : Nat) ∧ t 25 = 8 ∧
      t 28 = ↑(q+offset-8 : Nat) ∧ t 55 = ↑(q+offset : Nat) ∧
      ∀ j, StageK.copySafe j → j ≠ 55 → t j = m j := by
  have reg (j : Nat) (hj : j ≤ 55) : Addr H W j := last.down (by omega)
  have src := reg 24 (by decide)
  have len := reg 25 (by decide)
  have dst := reg 28 (by decide)
  have cur := reg 55 (by decide)
  let s₁ := write m 25 8
  let s₂ := write s₁ 24 (q-8 : Nat)
  let s₃ := write s₂ 55 (q+offset : Nat)
  have e₁ : Eval H W (.op (.literal 25 8)) m s₁ 1 :=
    .op (.literal len (reg 8 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=s₁) src cur len (last.down (j:=q-8) (by omega)).data
    (by simp [Bin.apply,s₁,write,ptr]; omega)
  have e₃ := Eval.binary .add (m:=s₂) cur cur (reg 11 (by decide)) last.data
    (by simp [Bin.apply,s₂,s₁,write,ptr,delta])
  have e₄ := Eval.binary .sub (m:=s₃) dst cur len (last.down (j:=q+offset-8) (by omega)).data
    (by simp [Bin.apply,s₃,s₂,s₁,write]; omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,?_,write_same ..,?_,?_⟩
  · simp [s₃,s₂,write]
  · simp [s₃,s₂,s₁,write]
  · simp [s₃,write]
  · rintro j ⟨_,h₁,h₂,h₃⟩ h₄
    simp [s₃,s₂,s₁,write,h₁,h₂,h₃,h₄]

def relocate := Cmd.seq amount (.seq pointers StageK.copy)

private theorem header_words (src : Header m q a M u L w r D F) (lo : 8 ≤ q) :
    QuotaK.Tape m (q-8) (StageK.header a M u L w r D F) := by
  have atIndex {i k v : Nat} (read : m i = v) (eq : k = i) : m k = v := eq.symm ▸ read
  exact ⟨src.field,atIndex src.dense (by omega),atIndex src.labels (by omega),
    atIndex src.digits (by omega),atIndex src.size (by omega),atIndex src.out (by omega),
    atIndex src.length (by omega),atIndex src.start (by omega),trivial⟩

theorem relocate_eval (ptr : m 55 = reservedTags n a M L 0)
    (left : m 40 = ↑(132*2^n : Nat)) (right : m 41 = ↑(133*2^n : Nat))
    (zero : m 2 = 0) (one : m 3 = 1)
    (src : Header m (reservedTags n a M L 0) a M u L w r D F)
    (lo : 135*2^n ≤ a) (last : Addr H W (tags n a M L))
    (hu : u ≤ tags n a M L) (hr : r ≤ tags n a M L) (hf : F ≤ tags n a M L)
    (dw : Data W (w : Int)) (dg : Data W (D : Int)) :
    ∃ t, Eval H W relocate m t 70 ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 55 = tags n a M L ∧
      Header t (tags n a M L) a M u L w r D F ∧
      (∀ j, QuotaK.retained j → j ≠ 55 → j < tags n a M L-8 ∨ tags n a M L ≤ j → t j = m j) := by
  have pow := Nat.two_pow_pos n
  have eq := tags_shift n a M L
  have hi := tags_eq n a M L
  have low : 88 ≤ reservedTags n a M L 0 := by omega
  have far := last
  rw [eq] at far
  obtain ⟨v,price,delta,keep⟩ := amount_eval ptr left right src.size low far
  obtain ⟨y,set,fromAddr,count,toAddr,cur,save⟩ := pointers_eval
    ((keep _ (by decide)).trans ptr) delta low far
  rw [←eq] at toAddr cur
  have same (j : Nat) (hj : j = 2 ∨ j = 3 ∨ QuotaK.retained j) (ne : j ≠ 55) : y j = m j := by
    unfold QuotaK.retained at hj
    exact (save j (by unfold StageK.copySafe; omega) ne).trans (keep j (by omega))
  have tape := header_words src (by omega)
  have read := QuotaK.tape_congr tape (t:=y) (fun j hj _ =>
    same j (by unfold QuotaK.retained; omega) (by omega))
  have fit := StageK.header_fit (a:=a) (M:=M) (L:=L) (by omega) (by omega)
    hu (by omega) hr last dg dw (last.down hf).data
  obtain ⟨t,copy,_,_,_,out,frame⟩ := StageK.copy_eval
    ((same 2 (by decide) (by decide)).trans zero) ((same 3 (by decide) (by decide)).trans one)
    fromAddr (by rw [StageK.header_length]; exact count) toAddr read fit (by omega)
    (by rw [StageK.header_length]; omega) (last.down (by rw [StageK.header_length]; omega))
  rw [StageK.header_length] at copy frame
  have saved (j : Nat) (hj : j ≤ 55) (safe : StageK.copySafe j) := frame j safe (by omega)
  refine ⟨_,price.seq (set.seq copy),?_,?_,(saved 55 (by decide) (by decide)).trans cur,
    StageK.header_tape (by omega) out,?_⟩
  · exact (saved 2 (by decide) (by decide)).trans ((same 2 (by decide) (by decide)).trans zero)
  · exact (saved 3 (by decide) (by decide)).trans ((same 3 (by decide) (by decide)).trans one)
  · intro j hj ne off
    exact (frame j (by unfold QuotaK.retained at hj; unfold StageK.copySafe; omega)
      (by omega)).trans (same j (.inr (.inr hj)) ne)

end MSSC.RAM.Flow.ChunkK
