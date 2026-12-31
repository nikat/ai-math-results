import MSSC.SweepCore

/-! Consume the five grid parameters from register 22. The output
stream begins at z and contains one triple for each of the r*k pairs. -/
namespace MSSC.RAM.Flow.GridK

variable {H W h a r b k z sp len : Nat} {m : Mem}

private def takeWord (i : Nat) : Cmd :=
  .seq (.op (.load i 22)) (.op (.add 22 22 3))

private theorem takeWord_eval (i : Nat) {v : Nat} {ws : List Nat}
    (reg : 11 ≤ i ∧ i ≤ 15) (ptr : m 22 = h) (one : m 3 = 1)
    (tape : QuotaK.Tape m h (v::ws)) (lo : 80 ≤ h)
    (last : Addr H W (h+1)) (fit : Data W (v : Int)) :
    ∃ t, Eval H W (takeWord i) m t 2 ∧ t i = v ∧ t 22 = ↑(h+1 : Nat) ∧
      t 3 = 1 ∧ QuotaK.Tape t (h+1) ws ∧ (∀ j, j ≠ 22 → j ≠ i → t j = m j) := by
  have cursor := last.down (j:=22) (by omega)
  have load := Eval.load (i:=i) (last.down (by omega)) cursor (last.down (by omega))
    fit ptr tape.1
  have inc := Eval.binary .add (m:=write m i v) cursor cursor (last.down (j:=3) (by omega))
    last.data (by simp [Bin.apply,write,show 22 ≠ i by omega,show 3 ≠ i by omega,ptr,one])
  have keep (j : Nat) (ne : j ≠ 22) (off : j ≠ i) :
      write (write m i v) 22 (h+1 : Nat) j = m j := by simp [write,ne,off]
  refine ⟨_,load.seq inc,?_,write_same ..,(keep 3 (by decide) (by omega)).trans one,
    QuotaK.tape_congr tape.2 (fun j _ _ => keep j (by omega) (by omega)),keep⟩
  simp [write,show i ≠ 22 by omega]

def read (sp len : Nat) : Cmd :=
  .seq (takeWord 11)
  (.seq (takeWord 12)
  (.seq (takeWord 13)
  (.seq (takeWord 14)
  (.seq (takeWord 15)
  (.seq (.op (.add sp 15 2)) (.op (.mul len 12 14)))))))

theorem read_eval (ptr : m 22 = h) (one : m 3 = 1) (zero : m 2 = 0)
    (tape : QuotaK.Tape m h [a,r,b,k,z]) (lo : 80 ≤ h) (last : Addr H W (h+5))
    (fa : Addr H W (a+2*r)) (fb : Addr H W (b+2*k)) (fz : Addr H W (z+3*(r*k)))
    (hs : 4 ≤ sp ∧ sp ≤ 7) (hl : 4 ≤ len ∧ len ≤ 7) (ne : sp ≠ len) :
    ∃ t, Eval H W (read sp len) m t 12 ∧ t 22 = ↑(h+5 : Nat) ∧
      t 11 = a ∧ t 12 = r ∧ t 13 = b ∧ t 14 = k ∧ t 15 = z ∧
      t sp = z ∧ t len = ↑(r*k : Nat) ∧
      (∀ l, l ≠ 22 → l ≠ sp → l ≠ len → (l < 11 ∨ 15 < l) → t l = m l) := by
  obtain ⟨s₁,e₁,h₁,p₁,o₁,t₁,f₁⟩ := takeWord_eval 11 (by decide) ptr one tape lo
    (last.down (by omega)) (fa.down (by omega)).data
  obtain ⟨s₂,e₂,h₂,p₂,o₂,t₂,f₂⟩ := takeWord_eval 12 (by decide) p₁ o₁ t₁ (by omega)
    (last.down (by omega)) (fa.down (by omega)).data
  obtain ⟨s₃,e₃,h₃,p₃,o₃,t₃,f₃⟩ := takeWord_eval 13 (by decide) p₂ o₂ t₂ (by omega)
    (last.down (by omega)) (fb.down (by omega)).data
  obtain ⟨s₄,e₄,h₄,p₄,o₄,t₄,f₄⟩ := takeWord_eval 14 (by decide) p₃ o₃ t₃ (by omega)
    (last.down (by omega)) (fb.down (by omega)).data
  have dz := (fz.down (j:=z) (by omega)).data
  obtain ⟨s₅,e₅,h₅,p₅,_,_,f₅⟩ := takeWord_eval 15 (by decide) p₄ o₄ t₄ (by omega) last dz
  have keep (j : Nat) (diff : j ≠ 22) (off : j < 11 ∨ 15 < j) : s₅ j = m j := by
    rw [f₅ j diff (by omega),f₄ j diff (by omega),f₃ j diff (by omega),
      f₂ j diff (by omega),f₁ j diff (by omega)]
  have ra : s₅ 11 = a := by
    rw [f₅ 11 (by decide) (by decide),f₄ 11 (by decide) (by decide),
      f₃ 11 (by decide) (by decide),f₂ 11 (by decide) (by decide),h₁]
  have rr : s₅ 12 = r := by
    rw [f₅ 12 (by decide) (by decide),f₄ 12 (by decide) (by decide),
      f₃ 12 (by decide) (by decide),h₂]
  have rb : s₅ 13 = b := by
    rw [f₅ 13 (by decide) (by decide),f₄ 13 (by decide) (by decide),h₃]
  have rk : s₅ 14 = k := (f₅ 14 (by decide) (by decide)).trans h₄
  have e₆ := Eval.binary .add (m:=s₅) (last.down (j:=sp) (by omega))
    (last.down (j:=15) (by omega)) (last.down (j:=2) (by omega)) dz
    (by simp [Bin.apply,h₅,keep 2 (by decide) (by decide),zero])
  have e₇ := Eval.binary .mul (m:=write s₅ sp z) (last.down (j:=len) (by omega))
    (last.down (j:=12) (by omega)) (last.down (j:=14) (by omega))
    (fz.down (j:=r*k) (by omega)).data
    (by simp [Bin.apply,write,show 12 ≠ sp by omega,show 14 ≠ sp by omega,rr,rk])
  have saved (j : Nat) (u : j ≠ sp) (v : j ≠ len) :
      write (write s₅ sp z) len (r*k : Nat) j = s₅ j := by simp [write,u,v]
  have above (j : Nat) (hj : 11 ≤ j) := saved j (by omega) (by omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),
    (above 22 (by decide)).trans p₅,(above 11 (by decide)).trans ra,
    (above 12 (by decide)).trans rr,(above 13 (by decide)).trans rb,
    (above 14 (by decide)).trans rk,(above 15 (by decide)).trans h₅,
    by simp [write,ne],write_same ..,?_⟩
  exact fun j diff u v off => (saved j u v).trans (keep j diff off)

end MSSC.RAM.Flow.GridK
