import MSSC.GridPoint
import MSSC.GridData

/-! Expand one row by varying the second table index. The signed
input values are read from the current pass at run time. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

def line := Cmd.loop 19 2 point

theorem line_eval (zero : m 2 = 0) (one : m 3 = 1)
    (ptr : m 18 = b) (rem : m 19 = ys.length)
    (row : m 16 = e.1) (addr : m 17 = e.2) (out : m 15 = z)
    (lo : 80 ≤ b) (sep : b+2*ys.length ≤ z)
    (far : Addr H W (z+3*ys.length))
    (tape : QuotaK.Tape m b (pairs ys))
    (rd : ∀ f ∈ ys, Valid W z m P e f) :
    ∃ t, Eval H W line m t (16*ys.length+1) ∧ t 15 = ↑(z+3*ys.length : Nat) ∧
      Stream t z (ys.map (P e)) ∧
      (∀ l, l ≠ 15 → (l < 18 ∨ 21 < l) → (l < z ∨ z+3*ys.length ≤ l) → t l = m l) := by
  have reg := far.down (j:=19) (by omega)
  induction ys generalizing m z b with
  | nil =>
    exact ⟨m,.done reg (by simp [rem]),by simpa using out,trivial,fun _ _ _ _ => rfl⟩
  | cons f ys ih =>
    rw [List.length_cons] at rem sep far ⊢
    have head := rd f List.mem_cons_self
    change QuotaK.Tape m b (f.1::f.2::pairs ys) at tape
    obtain ⟨v,ev,ptr',rem',out',a₁,a₂,a₃,frame⟩ :=
      point_eval ptr rem row addr out one tape.1 tape.2.1 head.val lo (by omega) head.lo
        head.hi (far.down (by omega)) head.fit head.data (far.down (by omega)).data
    have fixed (j : Nat) (hj : j < 15 ∨ j = 16 ∨ j = 17) :=
      frame j (by omega) (by omega) (.inl (by omega))
    have same (j : Nat) (lo : 80 ≤ j) (hi : j < z) :=
      frame j (by omega) (by omega) (.inl hi)
    have rest : QuotaK.Tape v (b+2) (pairs ys) := by
      apply QuotaK.tape_congr tape.2.2
      intro j hj hr
      rw [pairs_length] at hr
      exact same j (by omega) (by omega)
    have flag := (fixed 2 (by decide)).trans zero
    obtain ⟨t,go,endAt,read,save⟩ :=
      ih flag ((fixed 3 (by decide)).trans one) ptr' rem'
        ((fixed 16 (by decide)).trans row) ((fixed 17 (by decide)).trans addr) out'
        (by omega) (by omega) (far.down (by omega)) rest
        (fun g hg => (rd _ (List.mem_cons_of_mem _ hg)).change (by omega) same)
    rw [show 16*(ys.length+1)+1 = 1+14+1+(16*ys.length+1) by omega]
    refine ⟨_,.again reg (by omega) ev (reg.down (by decide)) (Int.le_of_eq flag) go,
      by rw [endAt]; omega,?_,?_⟩
    · rw [List.map_cons,HistK.Stream]
      refine ⟨?_,?_,?_,read⟩
      all_goals rw [save _ (by omega) (by omega) (.inl (by omega))]
      · rw [a₁,head.idx]
      · exact a₂
      · rw [a₃,head.unit]
    · intro l hl hw he
      exact (save l hl hw (by omega)).trans (frame l hl hw (by omega))

end MSSC.RAM.Flow.GridK
