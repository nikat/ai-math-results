import MSSC.ChunkPrefix

/-! A single preparation computes the positive records for every
later flush. Mask words, input labels and the report cursor survive. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK PayK

variable {n β k q i V J H W b a d : Nat} {f g h : Table n} {m t : Mem}
    {ls : List (Join.Label n)}
    (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)

def prepare := Cmd.seq start prefixCmd

def prepareTime (n M L : Nat) := 20+prefixTime n M L

theorem prepareTime_eq (n M L : Nat) :
    prepareTime n M L = CellSumK.prepareCost n M L + 18 := by
  unfold prepareTime prefixTime CellSumK.prepareCost
  omega

theorem ready_of_frame
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) m ls)
    (frame : ∀ j, QuotaK.retained j → j < a+2^(maps i).bits ∨
        payLabels n a (2^(maps i).bits) ls.length ≤ j → t j = m j) :
    PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) t ls ∧ t (d-1) = m (d-1) := by
  let M := 2^(maps i).bits
  let r := payLabels n a M ls.length
  let y := tags n a M ls.length
  have lo := rd.lo
  have pow := Nat.two_pow_pos n
  have posM : 0 < M := Nat.two_pow_pos _
  have room := rd.room
  have endAt := rd.far.down (j:=d) (by rw [KeyK.within_eq]; omega)
  have layout := reserveLayout (C:=0) (Nat.zero_le _) (endAt.down (Nat.le_trans room (by omega))) room
  have top : r ≤ d-6 := by
    have h : r ≤ d-ScoreK.offset (J-1)-3 := layout.top
    unfold ScoreK.offset at h
    omega
  have low : 80 ≤ r := by
    have h : a+M ≤ payWeights a M ls.length := layout.sep
    have past : payWeights a M ls.length+2^n ≤ r := layout.past
    omega
  have upper (j : Nat) (hj : r ≤ j) : t j = m j :=
    frame j (by unfold QuotaK.retained; omega) (.inr hj)
  have reg (j : Nat) (hj : j = 46 ∨ j = 49 ∨ j = 55) : t j = m j :=
    frame j (by unfold QuotaK.retained; omega) (.inl (by omega))
  have prev := rd.shared
  have sh : ShiftK.Shared (s.stagePlan F maps i) β k q V f g h t d := by
    refine ⟨(reg 49 (by decide)).trans prev.ptr,(upper _ (by omega)).trans prev.num,
      prev.first.change ?_,prev.second.change ?_,prev.prepared.transfer ?_,
      (reg 46 (by decide)).trans prev.modulus⟩
    · intro j hj _
      unfold ShapeK.srcA at hj
      exact upper j (by omega)
    · intro j hj _
      unfold ShapeK.srcC ShapeK.srcA at hj
      exact upper j (by omega)
    · intro j hj
      exact frame j (by unfold QuotaK.retained; omega) (.inl (by omega))
  refine ⟨⟨rd.keys,sh,(upper _ (by omega)).trans rd.count,(upper _ (by omega)).trans rd.ptr,
    ?_,(reg 55 (by decide)).trans rd.dst,(upper _ (by omega)).trans rd.cap,?_,?_,
    rd.lo,rd.beginAt,room,rd.far⟩,upper _ (by omega)⟩
  · apply QuotaK.tape_congr rd.masks
    intro j hj lim
    rw [maskTable_length] at lim
    exact frame j (by unfold QuotaK.retained; omega) (.inl lim)
  · exact rd.input.congr fun j hj _ => upper j hj
  · have sep : r+2*ls.length ≤ y-8 := layout.beforeLabels
    apply rd.data.transfer layout.header
    intro j hj _
    change y-8 ≤ j at hj
    exact upper j (by omega)

theorem prepare_eval (whole : s.Whole F) (pos : 0 < V)
    (width : 2*n+2*(maps i).bits+7 ≤ W) (zero : m 2 = 0) (one : m 3 = 1)
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) m ls) :
    ∃ t, Eval H W prepare m t (prepareTime n (2^(maps i).bits) ls.length) ∧ t 2 = 0 ∧ t 3 = 1 ∧
      PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) t ls ∧
      OrderK.Raw t (a+2^(maps i).bits) (ls.map fun l => (cellIndex l,0,(weight s F maps i l : Int))) ∧
      t (d-1) = m (d-1) ∧
      (∀ j, QuotaK.retained j → j < a+2^(maps i).bits ∨
        payLabels n a (2^(maps i).bits) ls.length ≤ j → t j = m j) := by
  let M := 2^(maps i).bits
  let r := payLabels n a M ls.length
  let y := tags n a M ls.length
  have lo := rd.lo
  have pow := Nat.two_pow_pos n
  have posM : 0 < M := Nat.two_pow_pos _
  have room := rd.room
  have endAt := rd.far.down (j:=d) (by rw [KeyK.within_eq]; omega)
  have layout := reserveLayout (C:=0) (Nat.zero_le _) (endAt.down (Nat.le_trans room (by omega))) room
  have last : Addr H W y := layout.last.down (Nat.le_add_right ..)
  have fit : Data W (↑(2*n+(maps i).bits : Nat)) :=
    ShiftK.fit (p:=2*n+(maps i).bits) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have dense := ShiftK.fit (W:=W) (by omega) (gross_le s F opened maps β k f g h i whole pos)
  obtain ⟨u,load,src,len,dst,size,labels,base,radix,two,save⟩ :=
    start_eval (F:=F) (M:=M) (L:=ls.length) rd.dst zero one
      rd.shared.prepared.head.x rd.shared.prepared.head.y rd.data lo last fit dense
  have mask := QuotaK.tape_congr rd.masks (t:=u) (fun j hj _ =>
    save j (by unfold QuotaK.retained; omega))
  have middle : a+M ≤ payWeights a M ls.length := layout.sep
  have past : payWeights a M ls.length+2^n ≤ r := layout.past
  have sep : r+2*ls.length ≤ y-8 := layout.beforeLabels
  have input : OrderK.PairsTape u r (labelPairs ls) := rd.input.congr (by
    intro j hj _
    change r ≤ j at hj
    exact save j (by unfold QuotaK.retained; omega))
  obtain ⟨t,build,raw,keep⟩ := prefix_eval (s.stageMap F maps i) ls
    ((save _ (by decide)).trans rd.shared.prepared.scaled.arrays.size)
    ((save _ (by decide)).trans zero) ((save _ (by decide)).trans one) two src len dst
    radix size base labels mask input (by omega) (by omega) (Nat.le_refl _) past
    (last.down (by omega))
  have same (j : Nat) (hj : QuotaK.retained j ∨ j = 2 ∨ j = 3)
      (off : j < a+M ∨ r ≤ j) : t j = m j := (keep j hj off).trans (save j hj)
  have frame (j : Nat) (hj : QuotaK.retained j) (off : j < a+M ∨ r ≤ j) :=
    same j (.inl hj) off
  obtain ⟨ready,prev⟩ := ready_of_frame s F opened maps rd frame
  exact ⟨_,load.seq build,(same 2 (by decide) (by omega)).trans zero,
    (same 3 (by decide) (by omega)).trans one,ready,raw,prev,frame⟩

end MSSC.RAM.Flow.ChunkK
