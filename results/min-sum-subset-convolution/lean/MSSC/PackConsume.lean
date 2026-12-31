import MSSC.PackCompose

/-! A score scan can feed the next RAM computation through one
private register. The continuation sees the score as a variable. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {v : I → Int} {T U : I → Nat} {d : I → Mem}

theorem Scan.continueWith (a : Scan S v T) (z : Write (S.bind v) d U) :
    Write S d (fun x => T x + U x) := by
  intro P
  obtain ⟨i,hi,run⟩ := a P
  obtain ⟨j,_,next⟩ := z (P.push v)
  refine ⟨max i j,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨e,G,hG,eu⟩ := next b (by omega)
  refine ⟨.seq c e,fun x => F x+G x,hF.add hG,?_⟩
  intro x m hm
  obtain ⟨u,l,le,a1,h1,val⟩ := (ev x).2 m hm
  have src : Source (P.push v) b x u := by
    refine ⟨?_,(hm.kept h1).heap⟩
    intro j
    change Option S.Vars at j
    cases j with
    | none => exact val
    | some j => exact (hm.kept h1).regs j
  obtain ⟨t,k,ke,a2,h2⟩ := eu x u src
  refine ⟨t,l+k,?_,(a1.mono (Nat.le_refl _) (Nat.le_add_right ..)).seq
    (a2.mono (Nat.le_refl _) (Nat.le_add_left ..)),fun j hj =>
      (h2.regs j (Nat.lt_succ_of_lt hj)).trans (h1 j (.inl hj)),h2.heap⟩
  dsimp
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans le (Nat.mul_le_mul_left _ (by omega)))
    (Nat.le_trans ke (Nat.mul_le_mul_left _ (by omega)))

theorem Scan.store {k : I → Nat} (a : Scan S v T) (idx : Reads S k)
    (inside : ∀ x, k x < S.h x) :
    Write S (fun x => write (S.data x) (k x) (v x)) T :=
  a.continueWith ((idx.bind v).store inside (Read.bound_arg S a.short))

end MSSC.Edition2
