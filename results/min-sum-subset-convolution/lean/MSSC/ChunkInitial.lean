import MSSC.ChunkBounds

/-! At the start of a buffered scan the dense sum pays for the genuine
answer and every pending report. The report tape starts empty. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK ExactFilter

variable {n β k q i V J H W b a d : Nat} {f g h : Table n} {m : Mem}
    {ls : List (Join.Label n)}
    (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)

def task (β k : Nat) (f g h : Table n) (i V a d : Nat) (ls : List (Join.Label n)) : Job n where
  s := s
  F := F
  opened := opened
  pay := weight s F maps i
  ls := ls
  a := a
  M := 2^(maps i).bits
  w := 2*n+(maps i).bits
  cap := (original s F opened maps β k f g h).cap
  ans := count V (original s F opened maps β k f g h)
  d := d

local notation "P" => task s F opened maps β k f g h i V a d ls

theorem initial
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) m ls)
    (whole : s.Whole F) (pos : 0 < V) (width : 2*n+2*(maps i).bits+7 ≤ W)
    (bits : AxisK.digits n β q+4 ≤ W) (fits : V ≤ 2^q)
    (raw : OrderK.Raw m (a+2^(maps i).bits)
      (ls.map fun l => (cellIndex l,0,(weight s F maps i l : Int)))) :
    (P).Sound H W ∧ (P).Pending W m
      (PayK.outputs (s.stagePlan F maps i) β k q pos f g h (addresses (maps i).bits)) ∧
    (P).credit m = 0 := by
  have dc := ShiftK.fit (W:=W) (by omega)
    (ScoreK.genuine_cap_whole s F opened maps β k f g h whole)
  have fit := ShiftK.fit (W:=W) (by omega) (gross_le s F opened maps β k f g h i whole pos)
  have ok : (P).Sound H W := by
    refine ⟨rd.keys,fun l => (weight_range s F maps i l).1,?_,Nat.le_add_right ..,
      ?_,dc,Nat.two_pow_pos _,rd.lo,?_,rd.far.down (j:=d) (by rw [KeyK.within_eq]; omega)⟩
    · intro l
      exact Nat.le_trans (weight_range s F maps i l).2
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left ..))
    · change 2*n+(maps i).bits+7 ≤ W
      omega
    · exact Nat.le_trans rd.room (show d-ScoreK.offset (J-1)-3 ≤ d-6 by unfold ScoreK.offset; omega)
  have fixed : (P).Fixed W m := by
    refine ⟨rd.shared.prepared.scaled.arrays.size,?_,rd.shared.prepared.head.x,
      rd.shared.prepared.head.y,?_,rd.shared.ptr,rd.cap,raw⟩
    · rw [rd.shared.prepared.head.bits]
      exact ShiftK.fit (p:=AxisK.digits n β q) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
    · rw [rd.shared.modulus]
      exact ShiftK.fit (by unfold AxisK.digits at bits; omega) fits
  let ys := stageTags s F maps i pos (AxisK.digits n β q) β k f g h
  have cur : (P).Current W m (gross s F opened maps β k f g h i V) [] ys := by
    refine ⟨fixed,rd.data,rd.dst,trivial,?_,?_,fit⟩
    · intro z hz
      change z ∈ ys at hz
      obtain ⟨l,hl,eq⟩ := stageTags_mem s F maps i pos (AxisK.digits n β q) β k f g h hz
      exact ⟨(tagLabel_eq F eq).symm ▸ hl,
        stageTags_valid s F maps i pos (AxisK.digits n β q) β k f g h z hz⟩
    · rw [show (P).bill [] = 0 from rfl,Nat.add_zero]
      exact gross_eq s F opened maps β k f g h i pos (AxisK.digits n β q) whole
  exact ⟨ok,⟨_,[],cur,Nat.zero_le _⟩,cur.credit.trans (Nat.mul_zero _)⟩

end MSSC.RAM.Flow.ChunkK
