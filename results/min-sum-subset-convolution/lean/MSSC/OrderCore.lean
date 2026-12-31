import MSSC.OrderPrepare

/-! Count modular reports from raw triples. All preparation, sorting,
and counting costs are independent of the number of matches. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W w D r a b c j i k N Q L : Nat} {m t : Mem}

variable {xs : List Triple}

def command := Cmd.seq prepare matchCount

def steps (d N : Nat) := d*(40*N+16)+40*N+20

def Intact (a b N : Nat) (m t : Mem) :=
  ∀ j, kept j → j < a ∨ a+2*N ≤ j → j < b ∨ b+2*N ≤ j → t j = m j

theorem command_eval (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs) (small : Small w xs)
    (fits : Q ≤ 2^k) (len : xs.length ≤ 2^L) (bits : w+k+2*L+4 ≤ W) :
    ∃ t l, l ≤ steps (w+k) xs.length ∧ Eval H W command m t l ∧
      t 27 = ↑(residualCount Q xs) ∧ Tape t (SliceK.front b c (w+k))
        (arrange (xs.map (convert pos)) (w+k)) ∧ Intact b c xs.length m t := by
  let d := w+k+2*L
  obtain ⟨s,ev,src,dst,size,digits,tape,save⟩ :=
    prepare_eval pos h room read small fits (by omega)
  have keys : ∀ e ∈ xs.map (convert pos), e.1 < 2^(w+k) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact code_lt pos _ (small x hx).1 fits
  have weights : ∀ e ∈ xs.map (convert pos), e.2.natAbs ≤ 2^d := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (small x hx).2.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have sq : xs.length*xs.length ≤ 2^d :=
    Nat.le_trans (Nat.mul_le_mul len len) (by
      rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t,l,time,run,result,out,frame⟩ := matches_eval (w:=d) (xs:=xs.map (convert pos))
    (by rw [List.length_map]; exact room.buffers) src dst
    (by rwa [List.length_map]) digits tape (by omega) keys weights
    (by rw [List.length_map]; exact Nat.le_trans len (Nat.pow_le_pow_right (by decide) (by omega)))
    (by rwa [List.length_map]) bits
  rw [List.length_map] at time frame
  rw [pairCount_convert] at result
  exact ⟨_,_,by unfold charge at time; unfold steps; omega,ev.seq run,result,out,
    fun j hj left right => (frame j hj left right).trans (save j hj left)⟩

theorem Intact.inputs (save : Intact b c xs.length m t)
    (h : Header m Q a b c xs.length k) (room : Layout H W a b c xs.length)
    (read : Raw m a xs) : Header t Q a b c xs.length k ∧ Raw t a xs := by
  have lo := room.src
  have hi := room.buffers.src
  have far := room.buffers.dst
  have eq (j : Nat) (hj : 27 < j ∧ j ≤ 46) := save j (by unfold kept; omega) (by omega) (by omega)
  refine ⟨⟨(eq _ (by decide)).trans h.src,(eq _ (by decide)).trans h.dst,
    (eq _ (by decide)).trans h.count,(eq _ (by decide)).trans h.alt,
    (eq _ (by decide)).trans h.digits,(eq _ (by decide)).trans h.modulus⟩,?_⟩
  have sep := room.sep
  have aux := room.aux
  exact raw_congr read (fun j hj top => save j (by unfold kept; omega) (by omega) (by omega))


theorem linked_count {X Y : Type} {us : List X} {vs : List Y}
    {A : X → Nat} {B : Y → Nat} {x z l : X → Int} {y r : Y → Int}
    {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc (command.emit pc)) (init : At H W pc m state)
    (tags : xs = tagged us vs A B x z y l r)
    (left : ∀ i ∈ us, 0 < l i) (right : ∀ j ∈ vs, r j ≤ 0)
    (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs) (small : Small w xs)
    (fits : Q ≤ 2^k) (len : xs.length ≤ 2^L) (bits : w+k+2*L+4 ≤ W) :
    ∃ t d, let result := RAM.run prog state d
           At H W (pc+command.size) t result ∧
           t 27 = ↑(hitCount Q us vs A B x z y) ∧
           Tape t (SliceK.front b c (w+k)) (arrange (xs.map (convert pos)) (w+k)) ∧
           Header t Q a b c xs.length (w+k) ∧ Raw t a xs ∧ Intact b c xs.length m t ∧
           d ≤ steps (w+k) (us.length+vs.length) ∧
           result.elapsed ≤ state.elapsed+d*W^2 ∧ space result ≤ H*W := by
  obtain ⟨t,d,cost,ev,ans,out,frame⟩ := command_eval pos h room read small fits len bits
  obtain ⟨done,time,mem⟩ := ev.cost code init
  obtain ⟨head,raw⟩ := frame.inputs h room read
  rw [tags,tagged_count _ _ _ _ _ _ _ _ _ _ left right] at ans
  rw [tags,tagged,List.length_append,List.length_map,List.length_map] at cost
  exact ⟨t,d,done,ans,out,head,raw,frame,cost,time,mem⟩

end MSSC.RAM.Flow.OrderK
