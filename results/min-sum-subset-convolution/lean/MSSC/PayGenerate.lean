import MSSC.PayReport
import MSSC.PayReserve
import MSSC.PayHeader

/-! Data at the handoff from dense summation to sparse correction.
Only the address masks and open labels are lists in the handoff. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier Mixed ExactFilter CellSumK

variable {n β k J q i V H W T d b a B : Nat} {f g h : Table n} {v m : Mem}
    {c : Cmd} {ls : List (Join.Label n)}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)

def labels := (s.cellKeys F).filter opened

structure Ready (β k q : Nat) (f g h : Table n) (i V J H W b a d B : Nat)
    (m : Mem) (ls : List (Join.Label n)) : Prop where
  keys : ls.Perm (labels s F opened)
  shared : ShiftK.Shared (s.stagePlan F maps i) β k q V f g h m d
  count : m (d-3) = ↑(2^(maps i).bits : Nat)
  ptr : m (d-2) = a
  masks : QuotaK.Tape m a (maskTable (s.stageMap F maps i))
  dst : m 55 = reservedTags n a (2^(maps i).bits) ls.length B
  cap : m (d-6) = (original s F opened maps β k f g h).cap
  input : OrderK.PairsTape m (payLabels n a (2^(maps i).bits) ls.length) (labelPairs ls)
  data : Header m (reservedTags n a (2^(maps i).bits) ls.length B)
    a (2^(maps i).bits) (payWeights a (2^(maps i).bits) ls.length) ls.length
    (2*n+(maps i).bits) (payLabels n a (2^(maps i).bits) ls.length)
    (gross s F opened maps β k f g h i V) (mask F).val
  lo : 135*2^n ≤ a
  beginAt : b ≤ a
  room : reservedLimit n a (2^(maps i).bits) ls.length B ≤ d-ScoreK.offset (J-1)-3
  far : Addr H W (KeyK.within s d)

def generate := Cmd.seq report PayK.header

theorem generate_eval (whole : s.Whole F) (hk : k ≤ β) (pos : 0 < V) (fits : V ≤ 2^q)
    (bits : AxisK.digits n β q+4 ≤ W) (width : 2*n+2*(maps i).bits+7 ≤ W)
    (le : ShiftK.answer (s.stagePlan F maps i) β k V f g h ≤ B)
    (rd : Ready s F opened maps β k q f g h i V J H W b a d B m ls) :
    let st := s.stagePlan F maps i
    let C := ShiftK.answer st β k V f g h
    let M := 2^(maps i).bits
    let r := payLabels n a M ls.length
    let y := reservedTags n a M ls.length B
    ∃ t l, ∃ zs : List OrderK.Report,
      l ≤ reportTime st (AxisK.digits n β q) C+27 ∧ Eval H W generate m t l ∧
      Source s F opened maps β k f g h i pos H W a (payWeights a M ls.length) r y
        (AxisK.digits n β q) t ls zs ∧
      r ≤ d-ScoreK.offset (J-1)-3 ∧
      a+12*(ls.length+zs.length)+2*zs.length ≤ d-ScoreK.offset (J-1)-3 ∧
      t 55 = (original s F opened maps β k f g h).cap ∧ t 54 = m 54 ∧
      ScoreK.Frame (Exact.stable (ScoreK.familyRegion s b d J)) m t := by
  let st := s.stagePlan F maps i
  let C := ShiftK.answer st β k V f g h
  let M := 2^(maps i).bits
  let r := payLabels n a M ls.length
  let y := reservedTags n a M ls.length B
  let u := payWeights a M ls.length
  have posM : 0 < M := Nat.two_pow_pos _
  have pow := Nat.two_pow_pos n
  have lo := rd.lo
  have low : 135 ≤ a := by omega
  have last := rd.far.down (j:=d) (by rw [KeyK.within_eq]; omega)
  have room := rd.room
  have layout := reserveLayout le (last.down (Nat.le_trans room (by omega))) room
  have mid : a+M ≤ y-8 := layout.beforeMasks
  have bound : y+2*C ≤ d-ScoreK.offset (J-1)-3 := layout.stop
  have lowY : 135 ≤ y := by omega
  have sep : y+2*C ≤ d-6 := by unfold ScoreK.offset at bound; omega
  have cap := ShiftK.fit (W:=W) (by omega)
    (ScoreK.genuine_cap_whole s F opened maps β k f g h whole)
  obtain ⟨v,l,zs,time,ev,z,o,src,num,c,tape,perm,fr⟩ := report_eval st rd.shared hk pos
    fits bits rd.count rd.ptr rd.masks rd.dst rd.cap cap lo (by change a+M ≤ y; omega) sep rd.far
  change ScanFrame st d y C m v at fr
  have card : zs.length = C :=
    perm.length_eq.trans (stageTags_length s F maps i pos (AxisK.digits n β q) β k f g h)
  have kept (j : Nat) (hj : QuotaK.retained j) (nj : j ≠ 43) (ne : j ≠ 55) (off : j < y) :
      v j = m j :=
    fr j ⟨⟨hj,nj⟩,.inl (by omega)⟩ ne (.inl off)
  have reg (j : Nat) (hj : j = 40 ∨ j = 41) :=
    kept j (by unfold QuotaK.retained; omega) (by omega) (by omega) (by omega)
  have data := rd.data.transfer layout.header (t:=v) (by
    intro j hj top
    change y-8 ≤ j at hj
    exact kept j (by unfold QuotaK.retained; omega) (by omega) (by omega) top)
  have dl : r+2*ls.length ≤ y-8 := layout.beforeLabels
  have du : u+2^n ≤ r := layout.past
  have da : a+M ≤ u := layout.sep
  have roomY := last.down (j:=y) (by omega)
  have dw : Data W (↑(2*n+(maps i).bits : Nat)) :=
    ShiftK.fit (p:=2*n+(maps i).bits) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have dg := ShiftK.fit (W:=W) (by omega) (gross_le s F opened maps β k f g h i whole pos)
  obtain ⟨t,load,start,len,out,size,digits,addr,dense,field,base,radix,two,save⟩ :=
    header_eval src z o ((reg 40 (by decide)).trans rd.shared.prepared.head.x)
      ((reg 41 (by decide)).trans rd.shared.prepared.head.y) data (by change 100 ≤ y; omega) roomY
      (roomY.down (j:=a) (by omega)).data (roomY.down (j:=M) (by omega)).data
      (roomY.down (j:=u) (by omega)).data (roomY.down (j:=ls.length) (by omega)).data dw
      (roomY.down (j:=r) (by omega)).data dg
      (roomY.down (j:=(mask F).val) (by have := (mask F).isLt; omega)).data
      (roomY.down (j:=2^n) (by omega)).data
  have fixedPart (j : Nat) (hj : j = 0 ∨ j = 32 ∨ j = 46 ∨ j = 54 ∨ 100 ≤ j ∧ j < y) :
      t j = m j := by
    have keep : QuotaK.retained j := by unfold QuotaK.retained; omega
    exact (save j (.inl keep)).trans (kept j keep (by omega) (by omega) (by omega))
  have same (j : Nat) (hj : j = 2 ∨ j = 3 ∨ j = 38 ∨ j = 39) :=
    save j (.inr hj)
  refine ⟨_,_,zs,Nat.add_le_add_right time 19,ev.seq load,?_,layout.top,?_,
    (save 55 (.inl (by decide))).trans c,fixedPart 54 (by omega),?_⟩
  · refine ⟨rd.keys,perm,(fixedPart 0 (by omega)).trans rd.shared.prepared.scaled.arrays.size,
      (same 2 (by decide)).trans z,(same 3 (by decide)).trans o,two,field,
      (same 38 (by decide)).trans src,(same 39 (by decide)).trans num,radix,base,size,digits,
      ?_,?_,dense,start,len,out,addr,?_,?_,?_,by omega,layout.sep,layout.free,layout.past,
      layout.next,?_,?_,?_⟩
    · rw [fixedPart 32 (by omega),rd.shared.prepared.head.bits]
      exact ShiftK.fit (p:=AxisK.digits n β q) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
    · rw [fixedPart 46 (by omega),rd.shared.modulus]
      exact ShiftK.fit (by unfold AxisK.digits at bits; omega) fits
    · apply QuotaK.tape_congr rd.masks
      intro j hj top
      rw [maskTable_length] at top
      change j < a+M at top
      exact fixedPart j (by omega)
    · apply rd.input.congr
      intro j hj top
      rw [labelPairs,List.length_map] at top
      change r ≤ j at hj
      change j < r+2*ls.length at top
      exact fixedPart j (by omega)
    · apply tape.congr
      intro j hj _
      change y ≤ j at hj
      exact save j (.inl (by unfold QuotaK.retained; omega))
    · rw [card]; exact layout.enough
    · rw [card]; exact layout.last
    · rw [card]; exact layout.far
  · rw [card]; exact layout.right
  · intro j hj
    have startAt := rd.beginAt
    rcases hj with h | h
    · have away := h.1.2.1
      have off := h.1.2.2.2.2.2
      exact (save j (.inl h.1.1.1.1)).trans (fr j h.1.1 (by omega) (by omega))
    · have keptReg : QuotaK.retained j := by unfold QuotaK.retained; omega
      exact (save j (.inl keptReg)).trans (fr j ⟨⟨keptReg,by omega⟩,.inl (by omega)⟩
        (by omega) (by omega))

end MSSC.RAM.Flow.PayK
