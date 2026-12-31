import MSSC.PackSparseAddress

/-! A width bound for all probes, independent of the number of
requests made by the calling program. -/
namespace MSSC.Edition2.Sparse
open RAM RAM.Flow Kron CyclicBank

variable {a b c K J digit m B : Nat} {Z : CyclicBank.Plan a b c K J digit}

def Small (B : Nat) (xs : List (Suffix.Record a m)) :=
  xs.length ≤ 2^B ∧ ∀ x ∈ xs, x.2.2.2.natAbs ≤ 2^B

theorem small_from_stream {d : Nat} {a₀ : Fin a} {pos : 0 < K} {xs : List (Suffix.Record a m)}
    (fine : HistK.Sound B B (points pos a₀ d xs)) : Small B xs := by
  refine ⟨by simpa only [points_length] using fine.1,?_⟩
  intro x hx
  have mem : FuseK.encode (FuseK.bundle pos a₀ (Suffix.pack d (m/K+1) x)) ∈
      points pos a₀ d xs :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hx))
  exact fine.2.2 _ mem

theorem sum_magnitude {A : Type} {C D : Nat} {l : List A} (f : A → Int)
    (len : l.length ≤ C) (small : ∀ x ∈ l, (f x).natAbs ≤ D) :
    (l.map f).sum.natAbs ≤ C*D := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ len)
  clear len
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le ..)
      (Nat.add_le_add (small x List.mem_cons_self)
        (ih fun y hy => small y (List.mem_cons_of_mem _ hy)))

def Binary (Z : CyclicBank.Plan a b c K J digit) :=
  ∀ x y z, (Z.T x y z).natAbs ≤ 1

theorem answer_bound (p : Task a b) (h : Binary Z)
    (left : Small B p.xs) (right : Small B p.ys)
    (z : Word c p.m) (s : Nat) (w : Int) :
    (Suffix.answer p.Q Z.T p.xs p.ys p.d z s w).natAbs ≤ 2^(B+(B+(B+B))) := by
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
  unfold Suffix.answer
  apply sum_magnitude _ left.1
  intro x hx
  apply sum_magnitude _ right.1
  intro y hy
  split
  · rw [Int.natAbs_mul,Int.natAbs_mul]
    have e := product_bound p.m 1 (fun i => Z.T (x.1 i) (y.1 i) (z i)) (fun _ => h _ _ _)
    rw [Nat.one_pow] at e
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (left.2 _ hx) (right.2 _ hy)) e)
      (by rw [Nat.mul_one];exact Nat.le_refl _)
  · exact Nat.zero_le _

variable {I : Type} {S : Scope I} {f : I → Task a b}

theorem Supply.magnitude (g : Supply S f) (h : Binary Z) :
    ∃ B, Poly S.n B ∧ ∀ i (z : Word c (f i).m) (s : Nat) (w : Int),
      (Suffix.answer (f i).Q Z.T (f i).xs (f i).ys (f i).d z s w).natAbs ≤ 2^B i := by
  obtain ⟨X,hx,fx⟩ := g.left.width Z.hk Z.a₀ g.count g.low g.width
  obtain ⟨Y,hy,fy⟩ := g.right.width Z.hk Z.b₀ g.count g.low g.width
  have A := hx.add hy
  exact ⟨_,A.add (A.add (A.add A)),fun i =>
    answer_bound (f i) h (small_from_stream (sound_mono (fx i) (Nat.le_add_right ..)))
      (small_from_stream (sound_mono (fy i) (Nat.le_add_left ..)))⟩

end MSSC.Edition2.Sparse
