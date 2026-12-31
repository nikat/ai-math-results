import MSSC.PackContext

/-! Sequential composition and uniform polynomial slack in the
price of a RAM pass. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {d e : I → Mem} {T U V : I → Nat}

theorem Write.skip (S : Scope I) : Write S S.data (fun _ => 0) := by
  intro P
  exact ⟨P.r+1,Nat.lt_succ_self _,fun _ _ => ⟨.skip,fun _ => 0,Poly.const _ _,
    fun _ m hm => ⟨m,0,Nat.zero_le _,.skip _,fun _ _ => rfl,hm.heap⟩⟩⟩

theorem Write.congr (a : Write S d T) (eq : ∀ x, d x = e x) : Write S e T :=
  (funext eq : d = e) ▸ a

theorem Write.reprice (a : Write S d T) (small : Poly S.n V)
    (le : ∀ x, T x ≤ V x * (U x+1)) : Write S d U := by
  intro P
  obtain ⟨R,hR,ev⟩ := a P
  refine ⟨R,hR,?_⟩
  intro b hb
  obtain ⟨c,F,cost,run⟩ := ev b hb
  refine ⟨c,fun x => F x*(V x+1),cost.mul (small.add (Poly.const _ 1)),?_⟩
  intro x m hm
  obtain ⟨t,l,le',work,ok⟩ := run x m hm
  refine ⟨t,l,Nat.le_trans le' ?_,work.mono (Nat.le_refl _)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),ok⟩
  dsimp
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul]
  have := le x
  omega

theorem Write.mono (a : Write S d T) (le : ∀ x, T x ≤ U x) : Write S d U :=
  a.reprice (Poly.const S.n 1) fun x => by
    simp only [Nat.one_mul]
    exact Nat.le_trans (le x) (Nat.le_succ _)

theorem Write.seq (a : Write S d T) (z : Write (S.update d) e U) :
    Write S e (fun x => T x + U x) := by
  intro P
  obtain ⟨i,hi,run⟩ := a P
  obtain ⟨j,_,next⟩ := z ⟨P.get,P.r,P.low⟩
  refine ⟨max i j,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨e,G,hG,eu⟩ := next b (by omega)
  refine ⟨.seq c e,fun x => F x+G x,hF.add hG,?_⟩
  intro x m hm
  obtain ⟨u,l,le,a1,h1⟩ := ev x m hm
  obtain ⟨t,k,ke,a2,h2⟩ := eu x u (h1.source hm)
  refine ⟨t,l+k,?_,(a1.mono (Nat.le_refl _) (Nat.le_add_right ..)).seq
    (a2.mono (Nat.le_refl _) (Nat.le_add_left ..)),fun j hj =>
      (h2.regs j hj).trans (h1.regs j hj),h2.heap⟩
  dsimp
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans le (Nat.mul_le_mul_left _ (by omega)))
    (Nat.le_trans ke (Nat.mul_le_mul_left _ (by omega)))

theorem Write.comp (a : Write S d T) (z : Write (S.update d) e T) : Write S e T :=
  (a.seq z).reprice (Poly.const S.n 2) fun _ => by omega

end MSSC.Edition2
