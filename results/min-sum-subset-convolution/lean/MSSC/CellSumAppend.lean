import MSSC.CellSumPackPay

/-! Append request records immediately after the payment records.
The source tape may sit beyond the combined output region. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join

variable {n H W a b q r K L i : Nat} {m : Mem} {F : Fin n → Bool}
    {zs : List OrderK.Report}

private def emit (i : Nat) (c : Cmd) : Cmd :=
  .seq (.op (.store 29 i)) (.seq (.op (.add 29 29 3)) c)

private theorem emit_step {x : Int} (one : m 3 = 1) (src : m i = x) (dst : m 29 = b)
    (lo : 80 ≤ b) (last : Addr H W (b+1)) (reg : Addr H W i) (fit : Data W x) :
    ∃ u, (∀ {c t k}, Eval H W c u t k → Eval H W (emit i c) m t (1+(1+k))) ∧
      u b = x ∧ u 29 = ↑(b+1 : Nat) ∧ (∀ j, j ≠ 29 → j ≠ b → u j = m j) := by
  have cur := last.down (j:=29) (by omega)
  have e₁ := Eval.store cur reg (last.down (by omega)) fit dst src
  have e₂ := Eval.binary .add (m:=write m b x) cur cur (last.down (j:=3) (by omega))
    last.data (by simp [Bin.apply,write,show 29 ≠ b by omega,show 3 ≠ b by omega,dst,one])
  refine ⟨_,fun e => e₁.seq (e₂.seq e),?_,write_same ..,?_⟩
  · simp [write,show b ≠ 29 by omega]
  · intro j h k
    simp [write,h,k]

private theorem emit_triple (zero : m 2 = 0) (one : m 3 = 1) (rem : m 25 = ↑(r+1 : Nat))
    (key : m 26 = K) (dst : m 29 = b) (lo : 80 ≤ b) (last : Addr H W (b+3))
    (ctr : Addr H W r) (fit : Data W (K : Int)) :
    ∃ t, Eval H W (emit 26 (emit 2 (emit 2 (.op (.sub 25 25 3))))) m t 7 ∧
      t 25 = r ∧ t 29 = ↑(b+3 : Nat) ∧ t b = K ∧ t (b+1) = 0 ∧ t (b+2) = 0 ∧
      (∀ j, j ≠ 25 → j ≠ 29 → j < b ∨ b+3 ≤ j → t j = m j) := by
  have reg := last.down (j:=2) (by omega)
  have cnt := last.down (j:=25) (by omega)
  have dz : Data W 0 := (reg.down (j:=0) (by decide)).data
  obtain ⟨u,e₁,h₁,d₁,s₁⟩ := emit_step one key dst lo
    (last.down (by omega)) (last.down (by omega)) fit
  have pass (j : Nat) (hj : j < 29) := s₁ j (by omega) (by omega)
  obtain ⟨v,e₂,h₂,d₂,s₂⟩ := emit_step ((pass _ (by decide)).trans one)
    ((pass _ (by decide)).trans zero) d₁ (by omega) (last.down (by omega)) reg dz
  have keep (j : Nat) (hj : j < 29) := (s₂ j (by omega) (by omega)).trans (pass _ hj)
  obtain ⟨w,e₃,h₃,d₃,s₃⟩ := emit_step ((keep _ (by decide)).trans one)
    ((keep _ (by decide)).trans zero) d₂ (by omega) last reg dz
  have safe (j : Nat) (hj : j < 29) := (s₃ j (by omega) (by omega)).trans (keep _ hj)
  have dec := Eval.binary .sub (m:=w) cnt cnt (last.down (j:=3) (by omega)) ctr.data
    (by simp [Bin.apply,safe _ (by decide : 25 < 29),safe _ (by decide : 3 < 29),one,rem])
  refine ⟨_,e₁ (e₂ (e₃ dec)),write_same ..,(write_other (by decide) _ _).trans d₃,?_,?_,?_,?_⟩
  · rw [write_other (by omega : b ≠ 25),s₃ _ (by omega) (by omega),s₂ _ (by omega) (by omega),h₁]
  · rw [write_other (by omega : b+1 ≠ 25),s₃ _ (by omega) (by omega),h₂]
  · rw [write_other (by omega : b+2 ≠ 25),h₃]
  · intro j h₁ h₂ away
    rw [write_other h₁,s₃ _ h₂ (by omega),s₂ _ h₂ (by omega),s₁ _ h₂ (by omega)]

theorem packTags_after_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (field : m 4 = (mask F).val) (src : m 21 = a) (rem : m 25 = zs.length)
    (radix : m 28 = ↑(2^n : Nat)) (dst : m 29 = b) (tape : OrderK.PairsTape m a zs)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)))
    (lo : 80 ≤ b) (sep : b+3*zs.length ≤ a) (last : Addr H W (a+2*zs.length))
    (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W packTags m t ((15*n+22)*zs.length+1) ∧
      t 29 = ↑(b+3*zs.length : Nat) ∧ OrderK.Raw t b (zs.map (tagTriple F)) ∧
      (∀ j, j ≠ 5 → j ≠ 6 → j < 11 ∨ 26 < j → j ≠ 29 →
        j < b ∨ b+3*zs.length ≤ j → t j = m j) := by
  have reg := last.down (j:=25) (by omega)
  induction zs generalizing m a b with
  | nil => exact ⟨m,.done reg (by simp [rem]),dst,trivial,fun _ _ _ _ _ _ => rfl⟩
  | cons z zs ih =>
    rw [List.length_cons] at rem sep last ⊢
    obtain ⟨T,J,rfl⟩ := valid z List.mem_cons_self
    obtain ⟨fst,snd,tail⟩ := tape
    obtain ⟨u,read,next,_,_,key,keep⟩ :=
      decode_eval dim zero one two field src fst snd radix (by omega) (last.down (by omega)) bits
    have safe (j : Nat) (hj : j = 2 ∨ j = 3 ∨ j = 25 ∨ j = 29) :=
      keep j (by omega) (by omega) (by omega) (by omega)
    have bound : T.val * 2^n + (J.val &&& (mask F).val) < 2^(2*n) := by
      rw [← masked_val F J]
      exact pack_lt T _
    have fit : Data W (↑(T.val * 2^n + (J.val &&& (mask F).val) : Nat)) :=
      Nat.le_trans (Kron.width_of_pow (m:=2*n)
        (by rw [Int.natAbs_natCast]; exact Nat.le_of_lt bound)) (by omega)
    obtain ⟨v,write,lower,advance,k,l,r,save⟩ := emit_triple
      ((safe _ (by decide)).trans zero) ((safe _ (by decide)).trans one)
      ((safe _ (by decide)).trans rem) key ((safe _ (by decide)).trans dst)
      (by omega) (last.down (by omega)) (last.down (by omega)) fit
    have pass (j : Nat) (h₅ : j ≠ 5) (h₆ : j ≠ 6) (hj : j < 11 ∨ 26 < j)
        (h₂₉ : j ≠ 29) (away : j < b ∨ b+3 ≤ j) :=
      (save j (by omega) h₂₉ away).trans (keep j h₅ h₆ (by omega) (by omega))
    have low (j : Nat) (hj : j ≤ 4 ∨ j = 10 ∨ j = 28) :=
      pass j (by omega) (by omega) (by omega) (by omega) (by omega)
    have flag := (low _ (by decide)).trans zero
    have rest : OrderK.PairsTape v (a+2) zs :=
      tail.congr (fun j hj top => pass j (by omega) (by omega) (by omega) (by omega) (by omega))
    obtain ⟨t,run,stop,out,fr⟩ := ih ((low _ (by decide)).trans dim) flag
      ((low _ (by decide)).trans one) ((low _ (by decide)).trans two)
      ((low _ (by decide)).trans field)
      ((save _ (by decide) (by decide) (by omega)).trans next) lower
      ((low _ (by decide)).trans radix) advance rest
      (fun z hz => valid z (List.mem_cons_of_mem _ hz)) (by omega) (by omega)
      (last.down (by omega))
    have head (j : Nat) (hj : b ≤ j) (top : j < b+3) :=
      fr j (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show (15*n+22)*(zs.length+1)+1 =
      1+((15*n+13)+7)+1+((15*n+22)*zs.length+1) by rw [Nat.mul_succ]; omega]
    refine ⟨t,.again reg (by rw [rem]; omega) (read.seq write) (reg.down (by decide))
      (Int.le_of_eq flag) run,?_,?_,?_⟩
    · rw [stop,show b+3+3*zs.length = b+3*(zs.length+1) by omega]
    · rw [List.map_cons,tagTriple_eq]
      exact ⟨(head _ (by omega) (by omega)).trans k,(head _ (by omega) (by omega)).trans l,
        (head _ (by omega) (by omega)).trans r,out⟩
    · intro j h₅ h₆ hj h₂₉ away
      exact (fr _ h₅ h₆ hj h₂₉ (by omega)).trans (pass _ h₅ h₆ hj h₂₉ (by omega))

variable (F : Fin n → Bool) (opened : Label n → Bool) (pay : Label n → Nat)
    (keys : List (Label n)) (zs : List OrderK.Report)

theorem payRaw_length_of_eq (len : (keys.filter opened).length = L) :
    (payRaw F opened pay keys zs).length = L + zs.length := by
  rw [payRaw_length,len]

variable {F zs}

theorem append_eval (len : (keys.filter opened).length = L)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (field : m 4 = (mask F).val) (src : m 21 = q) (rem : m 25 = zs.length)
    (radix : m 28 = ↑(2^n : Nat)) (dst : m 29 = ↑(a+3*L : Nat))
    (left : OrderK.Raw m a ((keys.filter opened).map fun l => (cellIndex l,0,(pay l : Int))))
    (tape : OrderK.PairsTape m q zs)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)))
    (lo : 80 ≤ a) (sep : a+3*(L+zs.length) ≤ q) (last : Addr H W (q+2*zs.length))
    (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W packTags m t ((15*n+22)*zs.length+1) ∧
      t 29 = ↑(a+3*(L+zs.length) : Nat) ∧ OrderK.Raw t a (payRaw F opened pay keys zs) ∧
      (∀ j, j ≠ 5 → j ≠ 6 → j < 11 ∨ 26 < j → j ≠ 29 →
        j < a+3*L ∨ a+3*(L+zs.length) ≤ j → t j = m j) := by
  obtain ⟨t,run,stop,right,frame⟩ := packTags_after_eval dim zero one two field src rem
    radix dst tape valid (by omega) (by omega) last bits
  rw [show a+3*L+3*zs.length = a+3*(L+zs.length) by omega] at stop frame
  refine ⟨t,run,stop,packTags_raw opened pay keys valid (OrderK.raw_congr left ?_) ?_,frame⟩
  · intro j hj top
    rw [List.length_map,len] at top
    exact frame j (by omega) (by omega) (by omega) (by omega) (.inl top)
  · rw [len]
    exact right

end MSSC.RAM.Flow.CellSumK
