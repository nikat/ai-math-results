import MSSC.CellSumDecode
import MSSC.EmitLinear

/-! Convert a stream of signed report pairs into raw sorting records.
Each occurrence gives a separate key, with zero residual and payload. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering

variable {n H W a b r K : Nat} {m : Mem} {F : Fin n → Bool} {zs : List OrderK.Report}

def tagTriple (F : Fin n → Bool) (z : OrderK.Report) : OrderK.Triple :=
  ((tagKey F z).1 * 2^n + (tagKey F z).2,0,0)

theorem tagTriple_eq (F : Fin n → Bool) (T J : Index n) :
    tagTriple F ((T.val : Int)+1,-(J.val : Int)) =
      (T.val * 2^n + (J.val &&& (mask F).val),0,0) := by
  simp [tagTriple,tagKey]

private theorem tag_lt (F : Fin n → Bool) (T J : Index n) :
    T.val * 2^n + (J.val &&& (mask F).val) < 2^(2*n) := by
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.and_lt_two_pow J.val (mask F).isLt) _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ T.isLt)

theorem tagTriple_small (F : Fin n → Bool)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int))) :
    OrderK.Small (2*n) (zs.map (tagTriple F)) := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  obtain ⟨T,J,rfl⟩ := valid _ hz
  rw [tagTriple_eq]
  exact ⟨tag_lt F T J,Nat.zero_le _,Nat.zero_le _⟩

theorem stageTags_valid {V : Nat} (s : Tier.Plan n) (F : Fin n → Bool) (maps : Nat → MapSpec n)
    (i : Nat) (pos : 0 < V) (d β k : Nat) (f g h : Table n) :
    ∀ z ∈ stageTags s F maps i pos d β k f g h,
      ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)) := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := allTags_mem (s.stagePlan F maps i) pos (AxisK.X β k f g h s.r)
    (AxisK.Y β k f g h s.r) (AxisK.Z β k f g h s.r) d hz
  let l := Join.recipient s.r x
  exact ⟨l.1,l.2,Prod.ext (Int.add_comm ..) rfl⟩

private def writeTag : Cmd :=
  .seq (.op (.store 29 26))
  (.seq (.op (.add 29 29 3))
  (.seq (.op (.store 29 2))
  (.seq (.op (.add 29 29 3))
  (.seq (.op (.store 29 2))
  (.seq (.op (.add 29 29 3))
        (.op (.sub 25 25 3)))))))

private theorem writeTag_eval (zero : m 2 = 0) (one : m 3 = 1) (rem : m 25 = ↑(r+1 : Nat))
    (key : m 26 = K) (dst : m 29 = b) (lo : 80 ≤ b) (last : Addr H W (b+3))
    (ctr : Addr H W r) (fit : Data W (K : Int)) :
    ∃ t, Eval H W writeTag m t 7 ∧ t 25 = r ∧ t 29 = ↑(b+3 : Nat) ∧
      t b = K ∧ t (b+1) = 0 ∧ t (b+2) = 0 ∧
      (∀ j, j ≠ 25 → j ≠ 29 → j < b ∨ b+3 ≤ j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 29) : Addr H W j := last.down (by omega)
  have unit := reg 3 (by decide)
  have src := reg 2 (by decide)
  have cur := reg 29 (by decide)
  have cnt := reg 25 (by decide)
  have a₁ := last.down (j:=b+1) (by omega)
  have a₂ := last.down (j:=b+2) (by omega)
  have dz : Data W 0 := (reg 0 (by decide)).data
  let s₁ := write m b K
  let s₂ := write s₁ 29 (b+1 : Nat)
  let s₃ := write s₂ (b+1) 0
  let s₄ := write s₃ 29 (b+2 : Nat)
  let s₅ := write s₄ (b+2) 0
  let s₆ := write s₅ 29 (b+3 : Nat)
  have e₁ := Eval.store cur (reg 26 (by decide)) (last.down (by omega)) fit dst key
  have e₂ := Eval.binary .add (m:=s₁) cur cur unit a₁.data
    (by simp [Bin.apply,s₁,write,show 29 ≠ b by omega,show 3 ≠ b by omega,dst,one])
  have e₃ := Eval.store (m:=s₂) cur src a₁ dz (write_same ..)
    (by simp [s₂,s₁,write,show 2 ≠ b by omega,zero])
  have e₄ := Eval.binary .add (m:=s₃) cur cur unit a₂.data
    (by simp [Bin.apply,s₃,s₂,s₁,write,show 29 ≠ b+1 by omega,show 3 ≠ b+1 by omega,
      show 3 ≠ b by omega,one] <;> omega)
  have e₅ := Eval.store (m:=s₄) cur src a₂ dz (write_same ..)
    (by simp [s₄,s₃,s₂,s₁,write,show 2 ≠ b+1 by omega,show 2 ≠ b by omega,zero])
  have e₆ := Eval.binary .add (m:=s₅) cur cur unit last.data
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,show 29 ≠ b+2 by omega,
      show 3 ≠ b+2 by omega,show 3 ≠ b+1 by omega,show 3 ≠ b by omega,one] <;> omega)
  have e₇ := Eval.binary .sub (m:=s₆) cnt cnt unit ctr.data
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,show 25 ≠ b+2 by omega,
      show 25 ≠ b+1 by omega,show 25 ≠ b by omega,show 3 ≠ b+2 by omega,
      show 3 ≠ b+1 by omega,show 3 ≠ b by omega,one,rem])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),write_same ..,?_,?_,?_,?_,?_⟩
  · simp [s₆,write]
  · simp [s₆,s₅,s₄,s₃,s₂,s₁,write,show b ≠ 25 by omega,show b ≠ 29 by omega]
  · simp [s₆,s₅,s₄,s₃,write,show b+1 ≠ 25 by omega,show b+1 ≠ 29 by omega]
  · simp [s₆,s₅,write,show b+2 ≠ 25 by omega,show b+2 ≠ 29 by omega]
  · intro j h₁ h₂ away
    simp [s₆,s₅,s₄,s₃,s₂,s₁,write,h₁,h₂,show j ≠ b by omega,
      show j ≠ b+1 by omega,show j ≠ b+2 by omega]

def packTags := Cmd.loop 25 2 (.seq decode writeTag)

theorem packTags_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (field : m 4 = (mask F).val) (src : m 21 = a) (rem : m 25 = zs.length)
    (radix : m 28 = ↑(2^n : Nat)) (dst : m 29 = b) (tape : OrderK.PairsTape m a zs)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)))
    (lo : 80 ≤ a) (sep : a+2*zs.length ≤ b) (last : Addr H W (b+3*zs.length))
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
      decode_eval dim zero one two field src fst snd radix lo (last.down (by omega)) bits
    have safe (j : Nat) (hj : j = 2 ∨ j = 3 ∨ j = 25 ∨ j = 29) :=
      keep j (by omega) (by omega) (by omega) (by omega)
    have fit : Data W (↑(T.val * 2^n + (J.val &&& (mask F).val) : Nat)) :=
      Nat.le_trans (Kron.width_of_pow (m:=2*n)
        (by rw [Int.natAbs_natCast]; exact Nat.le_of_lt (tag_lt F T J))) (by omega)
    obtain ⟨v,write,lower,advance,k,l,r,save⟩ := writeTag_eval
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

end MSSC.RAM.Flow.CellSumK
