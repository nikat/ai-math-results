import MSSC.JoinCore
import MSSC.OrderCore

/-! Counting uses the two linear sorting buffers and one result
register. Its time and space bounds have no term for emitted pairs. -/
namespace MSSC.RAM.Flow.OrderK
open Covering Covering.Join

variable {H W w a b c L Q k : Nat} {m : Mem} {xs : List Triple}

/-- The radix key and the largest running total each fit a single
word. Their bit widths need not be added. -/
theorem command_eval_max (pos : 0 < Q) (h : Header m Q a b c xs.length (w+k))
    (room : Layout H W a b c xs.length) (read : Raw m a xs) (small : Small w xs)
    (fits : Q ≤ 2^k) (len : xs.length ≤ 2^L) (bits : max (w+k) (2*L)+4 ≤ W) :
    ∃ t l, l ≤ steps (w+k) xs.length ∧ Eval H W command m t l ∧
      t 27 = ↑(residualCount Q xs) ∧ Intact b c xs.length m t := by
  let d := max (w+k) (2*L)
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
  obtain ⟨t,l,time,run,result,_,frame⟩ := matches_eval (w:=d) (xs:=xs.map (convert pos))
    (by rw [List.length_map]; exact room.buffers) src dst
    (by rwa [List.length_map]) digits tape (by omega) keys weights
    (by rw [List.length_map]; exact Nat.le_trans len (Nat.pow_le_pow_right (by decide) (by omega)))
    (by rwa [List.length_map]) bits
  rw [List.length_map] at time frame
  rw [pairCount_convert] at result
  exact ⟨_,_,by unfold charge at time; unfold steps; omega,ev.seq run,result,
    fun j hj left right => (frame j hj left right).trans (save j hj left)⟩

def linearCount := Cmd.seq locate command

def countSteps (d N : Nat) := d*(40*N+16)+40*N+27

theorem linearCount_eval_max (pos : 0 < Q) (src : m 28 = a) (size : m 30 = xs.length)
    (digits : m 32 = ↑(w+k : Nat)) (modulus : m 46 = Q)
    (lo : 80 ≤ a) (last : Addr H W (a+12*xs.length))
    (read : Raw m a xs) (small : Small w xs) (fits : Q ≤ 2^k)
    (len : xs.length ≤ 2^L) (bits : max (w+k) (2*L)+4 ≤ W) :
    ∃ t l, l ≤ countSteps (w+k) xs.length ∧ Eval H W linearCount m t l ∧
      t 27 = ↑(residualCount Q xs) ∧ Raw t a xs ∧ Limits a xs.length 0 m t := by
  obtain ⟨s,init,b,c,_,_,fr⟩ := locate_eval src size lo last
  have h : Header s Q a (a+3*xs.length) (a+7*xs.length) xs.length (w+k) :=
    ⟨(fr _ (by decide)).trans src,b,(fr _ (by decide)).trans size,c,
      (fr _ (by decide)).trans digits,(fr _ (by decide)).trans modulus⟩
  have fresh := raw_congr read (t:=s) (fun j hj _ => fr j (by unfold locateSafe; omega))
  obtain ⟨t,l,time,run,out,save⟩ := command_eval_max pos h (layout_linear lo last)
    fresh small fits len bits
  have frame : Limits a xs.length 0 m t :=
    fun j hj away => (save j hj.1 (by omega) (by omega)).trans (fr j hj.2)
  refine ⟨_,_,?_,init.seq run,out,?_,frame⟩
  · unfold steps at time
    unfold countSteps
    omega
  · exact raw_congr read (fun j hj top =>
      frame j (by unfold protectedReg kept locateSafe; omega) (.inl top))

theorem linearCount_eval (pos : 0 < Q) (src : m 28 = a) (size : m 30 = xs.length)
    (digits : m 32 = ↑(w+k : Nat)) (modulus : m 46 = Q)
    (lo : 80 ≤ a) (last : Addr H W (a+12*xs.length))
    (read : Raw m a xs) (small : Small w xs) (fits : Q ≤ 2^k)
    (len : xs.length ≤ 2^L) (bits : w+k+2*L+4 ≤ W) :
    ∃ t l, l ≤ countSteps (w+k) xs.length ∧ Eval H W linearCount m t l ∧
      t 27 = ↑(residualCount Q xs) ∧ Raw t a xs ∧ Limits a xs.length 0 m t :=
  linearCount_eval_max pos src size digits modulus lo last read small fits len (by omega)

variable {n B : Nat} {ts js : List (Index n)} {X Y Z : Table n}
  {D : MapSpec n} {u : Mask.Addr D.bits} {g : Index n}

theorem groupCount_eval_max (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k)
    (bits : max (n+B+2+k) (2*(n+1))+4 ≤ W)
    (src : m 28 = a) (size : m 30 = groupSize D u ts js g.val)
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (lo : 80 ≤ a) (last : Addr H W (a+region g))
    (read : Raw m a (groupRaw D u X Y Z ts js g.val)) :
    ∃ t l, l ≤ countSteps (n+B+2+k) (groupSize D u ts js g.val) ∧
      Eval H W linearCount m t l ∧ t 27 = ↑(groupCount D u Q X Y Z ts js g.val) ∧
      Raw t a (groupRaw D u X Y Z ts js g.val) ∧ Limits a (groupSize D u ts js g.val) 0 m t := by
  have len : (groupRaw D u X Y Z ts js g.val).length = groupSize D u ts js g.val :=
    groupRaw_size D u X Y Z ts js g.val
  have room := region_bound D u Q X Y Z ht hj g
  have num : (groupRaw D u X Y Z ts js g.val).length ≤ 2^(n+1) := by
    rw [len,Nat.pow_succ]
    exact Nat.le_trans (group_bounds D u ht hj g).2 (by have := Nat.two_pow_pos n; omega)
  obtain ⟨t,l,time,ev,out,raw,save⟩ := linearCount_eval_max pos src (by rw [len]; exact size)
    digits modulus lo (last.down (by rw [len]; omega)) read
    (groupRaw_small D u X Y Z ts js g.val hx hy hz) fits num bits
  rw [len] at time save
  rw [groupRaw_count] at out
  exact ⟨_,_,time,ev,out,raw,save⟩

theorem groupCount_eval (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k)
    (bits : n+B+2+k+2*(n+1)+4 ≤ W)
    (src : m 28 = a) (size : m 30 = groupSize D u ts js g.val)
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (lo : 80 ≤ a) (last : Addr H W (a+region g))
    (read : Raw m a (groupRaw D u X Y Z ts js g.val)) :
    ∃ t l, l ≤ countSteps (n+B+2+k) (groupSize D u ts js g.val) ∧
      Eval H W linearCount m t l ∧ t 27 = ↑(groupCount D u Q X Y Z ts js g.val) ∧
      Raw t a (groupRaw D u X Y Z ts js g.val) ∧ Limits a (groupSize D u ts js g.val) 0 m t :=
  groupCount_eval_max pos ht hj hx hy hz fits (by omega) src size digits modulus lo last read

end MSSC.RAM.Flow.OrderK
