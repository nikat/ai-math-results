import MSSC.DonorCore

/-! Read the row, offset, weight and destination of one requested tensor entry. -/
namespace MSSC.RAM.Flow.CollectK

variable {H W a r row addr weight dst : Nat} {m : Mem}

private def read (i : Nat) : Cmd := .seq (.op (.load i 24)) (.op (.add 24 24 3))

private theorem read_eval (i : Nat) {x : Nat} {xs : List Nat}
    (reg : 15 ≤ i ∧ i ≤ 18) (one : m 3 = 1) (ptr : m 24 = a)
    (tape : QuotaK.Tape m a (x::xs)) (fit : Data W (x : Int))
    (lo : 80 ≤ a) (last : Addr H W (a+1)) :
    ∃ t, Eval H W (read i) m t 2 ∧ t i = x ∧ t 3 = 1 ∧ t 24 = ↑(a+1 : Nat) ∧
      QuotaK.Tape t (a+1) xs ∧ (∀ j, j ≠ i → j ≠ 24 → t j = m j) := by
  have r₂₄ := last.down (j:=24) (by omega)
  have e₁ := Eval.load (i:=i) (last.down (by omega)) r₂₄ (last.down (by omega)) fit ptr tape.1
  have e₂ := Eval.binary .add (m:=write m i x) r₂₄ r₂₄ (last.down (j:=3) (by omega)) last.data
    (by simp [Bin.apply,write,show 24 ≠ i by omega,show 3 ≠ i by omega,one,ptr])
  have keep (j : Nat) (hi : j ≠ i) (hj : j ≠ 24) :
      write (write m i x) 24 (a+1 : Nat) j = m j := by simp [write,hi,hj]
  refine ⟨_,e₁.seq e₂,?_,(keep 3 (by omega) (by decide)).trans one,write_same ..,?_,keep⟩
  · simp [write,show i ≠ 24 by omega]
  · exact QuotaK.tape_congr tape.2 (fun j _ _ => keep j (by omega) (by omega))

def fetch : Cmd :=
  .seq (read 15)
  (.seq (read 16)
  (.seq (read 17)
  (.seq (read 18) (.op (.sub 25 25 3)))))

theorem fetch_eval (one : m 3 = 1) (ptr : m 24 = a) (rem : m 25 = ↑(r+1 : Nat))
    (tape : QuotaK.Tape m a [row,addr,weight,dst])
    (dr : Data W (row : Int)) (da : Data W (addr : Int))
    (dw : Data W (weight : Int)) (dd : Data W (dst : Int))
    (lo : 80 ≤ a) (last : Addr H W (a+4)) (ctr : Addr H W r) :
    ∃ t, Eval H W fetch m t 9 ∧ t 15 = row ∧ t 16 = addr ∧ t 17 = weight ∧ t 18 = dst ∧
      t 24 = ↑(a+4 : Nat) ∧ t 25 = r ∧
      (∀ j, j < 15 ∨ 18 < j → j ≠ 24 → j ≠ 25 → t j = m j) := by
  obtain ⟨s₁,e₁,h₁,o₁,p₁,t₁,f₁⟩ :=
    read_eval 15 (by decide) one ptr tape dr lo (last.down (by omega))
  obtain ⟨s₂,e₂,h₂,o₂,p₂,t₂,f₂⟩ :=
    read_eval 16 (by decide) o₁ p₁ t₁ da (by omega) (last.down (by omega))
  obtain ⟨s₃,e₃,h₃,o₃,p₃,t₃,f₃⟩ :=
    read_eval 17 (by decide) o₂ p₂ t₂ dw (by omega) (last.down (by omega))
  obtain ⟨s₄,e₄,h₄,o₄,p₄,_,f₄⟩ := read_eval 18 (by decide) o₃ p₃ t₃ dd (by omega) last
  have keep (j : Nat) (hj : j < 15 ∨ 18 < j) (ne : j ≠ 24) : s₄ j = m j := by
    rw [f₄ j (by omega) ne,f₃ j (by omega) ne,f₂ j (by omega) ne,f₁ j (by omega) ne]
  have r₂₅ := last.down (j:=25) (by omega)
  have e₅ := Eval.binary .sub (m:=s₄) r₂₅ r₂₅ (last.down (j:=3) (by omega)) ctr.data
    (by simp [Bin.apply,keep 25 (by decide) (by decide),rem,o₄])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [write,f₄ 15 (by decide) (by decide),f₃ 15 (by decide) (by decide),
      f₂ 15 (by decide) (by decide),h₁]
  · simp [write,f₄ 16 (by decide) (by decide),f₃ 16 (by decide) (by decide),h₂]
  · simp [write,f₄ 17 (by decide) (by decide),h₃]
  · simp [write,h₄]
  · exact p₄
  · intro j hj ne ne'
    simp [write,ne',keep j hj ne]

end MSSC.RAM.Flow.CollectK
