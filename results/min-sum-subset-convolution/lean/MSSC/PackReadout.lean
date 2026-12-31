import MSSC.PackLive

/-! Variable-index access to genuine signed prefixes, their next
digits and the current minimum. Each instruction sequence preserves
the tape. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {g : Nat} {q : I → Tape g}

theorem Reads.register {k : I → Nat} (reg : ∃ j, ∀ x, S.arg x j = k x)
    (small : Short S.n (fun x => k x)) : Reads S k := by
  obtain ⟨j,eq⟩ := reg
  have short : Short S.n (fun x => S.arg x j) := by simp only [eq]; exact small
  exact (Read.argument (S:=S) j short).congr eq

namespace Live
theorem nSize (h : Live S q) : Poly S.n (fun x => (q x).n) :=
  (Poly.size _).le fun x => by rw [h.size]; exact Nat.le_add_right ..

theorem bSize (h : Live S q) : Poly S.n (fun x => (q x).β) :=
  (Poly.size _).le fun x => by rw [h.size]; exact Nat.le_add_left ..

theorem dim (h : Live S q) : Reads S (fun x => (q x).n) :=
  Reads.register h.dimReg (short_poly h.nSize)

theorem bits (h : Live S q) : Reads S (fun x => (q x).β) :=
  Reads.register h.bitReg (short_poly h.bSize)

theorem off (h : Live S q) : Reads S (fun x => (q x).off) :=
  Reads.register h.offReg (short_of_power h.nSize (fun x => (q x).small))

theorem count (h : Live S q) : Reads S (fun x => 2^(q x).n) :=
  (Reads.const S 2).power h.dim h.nSize

theorem start (h : Live S q) : Reads S (fun x => Scale.start (q x).n) :=
  ((Reads.const S 128).mul h.count).add ((Reads.const S 2).mul h.count)

variable {i : (x : I) → Index (q x).n}

private theorem lookup (h : Live S q) {k : I → Nat} {v : I → Int}
    (address : Reads S k) (bound : ∀ x, k x < 132*2^(q x).n)
    (eq : ∀ x, S.data x (k x-(q x).off) = v x)
    (small : ∀ x, (v x).natAbs ≤ 2^((q x).β+2)) :
    Read S v := by
  have size := short_of_power (h.bSize.add (Poly.const _ 2)) small
  have inside (x : I) : k x-(q x).off < S.h x := by
    have := h.room x
    have := bound x
    have power := (q x).small
    have pos : 0 < 2^(q x).n := Nat.two_pow_pos _
    omega
  have fit : Short S.n (fun x => S.data x (k x-(q x).off)) := by
    simp only [eq]
    exact size
  exact ((address.sub h.off).load inside fit).congr eq

theorem firstWord (h : Live S q) (idx : Reads S (fun x => (i x).val)) :
    Read S (fun x => Scale.word (q x).β (q x).k (q x).left (i x)) := by
  apply h.lookup (h.start.add idx) _ (fun x => h.left x (i x))
    (fun x => AxisK.word_bound (q x).hk _ _)
  intro x
  have := (i x).isLt
  dsimp [Scale.start,Pack.base]
  omega

theorem secondWord (h : Live S q) (idx : Reads S (fun x => (i x).val)) :
    Read S (fun x => Scale.word (q x).β (q x).k (q x).right (i x)) := by
  apply h.lookup ((h.start.add h.count).add idx) _ (fun x => h.right x (i x))
    (fun x => AxisK.word_bound (q x).hk _ _)
  intro x
  have := (i x).isLt
  dsimp [Scale.start,Pack.base]
  omega

theorem minima (h : Live S q) (idx : Reads S (fun x => (i x).val)) :
    Read S (fun x => AxisK.minima (q x).n (q x).m (i x)) := by
  have addr : Reads S (fun x => recordAddr (q x).n (i x).val) :=
    ((Reads.const S 64).add ((Reads.const S 3).mul h.count)).add ((Reads.const S 3).mul idx)
  apply h.lookup addr _ (fun x => h.rows x (i x))
  · intro x
    have bound := AxisK.minima_bound (q x).ready (q x).hk (i x)
    rw [show (2:Int)^((q x).β+2) = ↑((2:Nat)^((q x).β+2)) by rw [Int.natCast_pow]; rfl] at bound
    omega
  · intro x
    have := (i x).isLt
    have := Nat.two_pow_pos (q x).n
    dsimp [recordAddr]
    omega

end Live
end MSSC.Edition2
