import MSSC.PayReserve

/-! A chunk reuses the labels after the persistent kernel table. The
scratch interval for its join ends before the eight report control cells.
Neither the scratch space nor the buffer depends on the total hit count. -/
namespace MSSC.RAM.Flow.ChunkK
open PayK

def storage (n L : Nat) := 9*L+5*2^n
def scratch (n a M L : Nat) := payLabels n a M L + 2*L
def tags (n a M L : Nat) := reservedTags n a M L (storage n L)

def peak (n a M L C : Nat) :=
  max (scratch n a M L+12*(L+C)+2*C) (tags n a M L+2*C)

variable {H W n a M L C : Nat}

theorem scratch_eq (n a M L : Nat) :
    scratch n a M L = a+M+5*L+2^n := by
  unfold scratch payLabels payWeights
  omega

theorem tags_eq (n a M L : Nat) :
    tags n a M L = a+M+32*L+16*2^n+8 := by
  unfold tags reservedTags payTags payLabels payWeights storage
  omega

theorem reserve_eq (n a M L : Nat) :
    reservedLimit n a M L (storage n L) = a+M+138*L+71*2^n+8 := by
  unfold reservedLimit payLimit storage
  omega

theorem scratch_room (le : C ≤ L+2^n) :
    scratch n a M L+12*(L+C)+2*C ≤ tags n a M L-8 := by
  rw [scratch_eq,tags_eq]
  omega

theorem peak_eq (le : C ≤ L+2^n) :
    peak n a M L C = a+M+32*L+16*2^n+8+2*C := by
  have room := scratch_room (a:=a) (M:=M) le
  rw [peak,Nat.max_eq_right (by omega),tags_eq]

theorem peak_full (n a M L : Nat) :
    peak n a M L (L+2^n) = a+M+34*L+18*2^n+8 := by
  rw [peak_eq (Nat.le_refl _)]
  omega

theorem peak_le (le : C ≤ L+2^n) :
    peak n a M L C ≤ peak n a M L (L+2^n) := by
  rw [peak_eq le,peak_full]
  omega

structure Layout (H W n a M L C : Nat) : Prop where
  low : 80 ≤ a
  mask : a+M ≤ payWeights a M L
  raw : a+3*L ≤ payWeights a M L
  weights : payWeights a M L+2^n ≤ payLabels n a M L
  labels : payLabels n a M L+2*L ≤ scratch n a M L
  scratchLow : 80 ≤ scratch n a M L
  room : scratch n a M L+12*(L+C)+2*C ≤ tags n a M L-8
  tagsLow : a ≤ tags n a M L-8
  limit : Addr H W (reservedLimit n a M L (storage n L))
  far : Addr H W (scratch n a M L+12*(L+C)+2*C)
  last : Addr H W (tags n a M L+2*C)
  stop : tags n a M L+2*C ≤ reservedLimit n a M L (storage n L)

theorem layout (low : 80 ≤ a)
    (last : Addr H W (reservedLimit n a M L (storage n L))) (le : C ≤ L+2^n) :
    Layout H W n a M L C := by
  have pos := Nat.two_pow_pos n
  have prev := reserveLayout (C:=C) (by unfold storage; omega) last (Nat.le_refl _)
  have room := scratch_room (a:=a) (M:=M) le
  have eq := scratch_eq n a M L
  have high : tags n a M L+2*C ≤ reservedLimit n a M L (storage n L) := prev.stop
  exact ⟨low,prev.sep,prev.free,prev.past,Nat.le_refl _,by omega,room,by omega,last,
    last.down (by omega),prev.last,high⟩

theorem Layout.tagsLarge (lay : Layout H W n a M L C) (min : 3 ≤ n) :
    135 ≤ tags n a M L := by
  have h : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) min
  have := lay.low
  rw [tags_eq]
  omega

end MSSC.RAM.Flow.ChunkK
