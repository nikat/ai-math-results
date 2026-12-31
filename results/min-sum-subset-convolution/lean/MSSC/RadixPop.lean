import MSSC.ButterflyMasks

/-! Count set bits by repeatedly halving the contiguous mask index.
The mask constructor adds a most significant bit, whereas the loop
consumes one least significant bit per iteration. -/
namespace MSSC.RAM.Flow.Radix
open Butterfly Suffix

private theorem halve {n : Nat} (a : Mask.Addr (n+1)) :
    ∃ b : Mask.Addr n, offset b = offset a / 2 ∧ weight a = weight b + offset a % 2 := by
  induction n with
  | zero =>
    cases a with
    | cons bit x =>
      cases x
      cases bit <;> exact ⟨.nil,rfl,rfl⟩
  | succ n ih =>
    cases a with
    | cons bit x =>
      obtain ⟨y,div,wt⟩ := ih x
      refine ⟨.cons bit y,?_,?_⟩
      · cases bit <;> simp only [offset,Nat.pow_succ,div] <;> omega
      · cases bit <;> simp only [weight,offset,Nat.pow_succ,wt] <;> omega

private def peel : Cmd :=
  .seq (.op (.div 30 28 4))
  (.seq (.op (.add 31 30 30))
  (.seq (.op (.sub 31 28 31))
  (.seq (.op (.add 27 27 31))
  (.seq (.op (.add 28 30 2))
        (.op (.sub 29 29 3))))))

def pop : Cmd :=
  .seq (.op (.literal 27 0))
  (.seq (.op (.add 28 26 2))
  (.seq (.op (.add 29 0 2))
        (.loop 29 2 peel)))

variable {n H W N : Nat} {m : Mem}

private theorem peel_eval {q c : Nat} (z : m 2 = 0) (o : m 3 = 1) (two : m 4 = 2)
    (acc : m 27 = c) (word : m 28 = q) (cnt : m 29 = ↑(n+1 : Nat))
    (reg : Addr H W N) (room : 31 ≤ N) (sum : c+(n+1) ≤ N) (small : q ≤ N) :
    ∃ t, Eval H W peel m t 6 ∧ t 27 = ↑(c+q%2 : Nat) ∧
      t 28 = ↑(q/2 : Nat) ∧ t 29 = n ∧ (∀ j, j < 27 ∨ 31 < j → t j = m j) := by
  have a₂ : Addr H W 2 := reg.down (by omega)
  have a₃ : Addr H W 3 := reg.down (by omega)
  have a₄ : Addr H W 4 := reg.down (by omega)
  have a₂₇ : Addr H W 27 := reg.down (by omega)
  have a₂₈ : Addr H W 28 := reg.down (by omega)
  have a₂₉ : Addr H W 29 := reg.down (by omega)
  have a₃₀ : Addr H W 30 := reg.down (by omega)
  have a₃₁ : Addr H W 31 := reg.down room
  have half : Addr H W (q/2) := reg.down (by omega)
  let s₁ := write m 30 ((q/2 : Nat) : Int)
  let s₂ := write s₁ 31 ((2*(q/2) : Nat) : Int)
  let s₃ := write s₂ 31 ((q%2 : Nat) : Int)
  let s₄ := write s₃ 27 ((c+q%2 : Nat) : Int)
  let s₅ := write s₄ 28 ((q/2 : Nat) : Int)
  have e₁ := Eval.binary .div (m:=m) a₃₀ a₂₈ a₄ half.data
    (by rw [Bin.apply,word,two,Int.natCast_ediv]; rfl)
  have e₂ := Eval.binary .add (m:=s₁) a₃₁ a₃₀ a₃₀
    (reg.down (j:=2*(q/2)) (by omega)).data (by rw [Bin.apply,Nat.two_mul,Int.natCast_add]; rfl)
  have e₃ := Eval.binary .sub (m:=s₂) a₃₁ a₂₈ a₃₁ (reg.down (j:=q%2) (by omega)).data (by
    simp [Bin.apply,s₂,s₁,write,word]
    omega)
  have e₄ := Eval.binary .add (m:=s₃) a₂₇ a₂₇ a₃₁ (reg.down (j:=c+q%2) (by omega)).data
    (by simp [Bin.apply,s₃,s₂,s₁,write,acc])
  have e₅ := Eval.binary .add (m:=s₄) a₂₈ a₃₀ a₂ half.data
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,z])
  have e₆ := Eval.binary .sub (m:=s₅) a₂₉ a₂₉ a₃ (reg.down (j:=n) (by omega)).data
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,cnt,o])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,write_same ..,?_⟩
  · simp [s₅,s₄,write]
  · simp [s₅,write]
  · intro j hj
    simp [s₅,s₄,s₃,s₂,s₁,write,show j ≠ 27 by omega,show j ≠ 28 by omega,
      show j ≠ 29 by omega,show j ≠ 30 by omega,show j ≠ 31 by omega]

private theorem scan_eval {c : Nat} (a : Mask.Addr n)
    (z : m 2 = 0) (o : m 3 = 1) (two : m 4 = 2) (acc : m 27 = c)
    (word : m 28 = ↑(offset a)) (cnt : m 29 = n)
    (reg : Addr H W N) (room : 31 ≤ N) (sum : c+n ≤ N) (small : offset a ≤ N) :
    ∃ t, Eval H W (.loop 29 2 peel) m t (8*n+1) ∧ t 27 = ↑(c+weight a : Nat) ∧
      (∀ j, j < 27 ∨ 31 < j → t j = m j) := by
  have guard : Addr H W 29 := reg.down (by omega)
  induction n generalizing c m with
  | zero =>
    cases a
    exact ⟨m,.done guard (by rw [cnt]; decide),acc,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨b,d,w⟩ := halve a
    obtain ⟨s,step,acc',word',cnt',save⟩ := peel_eval z o two acc word cnt reg room sum small
    have sz := (save 2 (by omega)).trans z
    rw [←d] at word'
    obtain ⟨t,rest,out,keep⟩ := ih b sz ((save 3 (by omega)).trans o)
      ((save 4 (by omega)).trans two) acc' word' cnt' (by omega) (by omega)
    refine ⟨t,?_,?_,fun j hj => (keep j hj).trans (save j hj)⟩
    · rw [show 8*(n+1)+1 = 1+6+1+(8*n+1) by omega]
      exact .again guard (by omega) step (guard.down (by decide)) (Int.le_of_eq sz) rest
    · rw [out,w]
      omega

theorem pop_exact (a : Mask.Addr n) (sz : m 0 = n) (z : m 2 = 0) (o : m 3 = 1)
    (two : m 4 = 2) (num : m 26 = ↑(offset a))
    (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    ∃ t, Eval H W pop m t (8*n+4) ∧ t 27 = ↑(weight a) ∧
      (∀ j, j < 27 ∨ 31 < j → t j = m j) := by
  have pos := Nat.two_pow_pos n
  have room : 31 ≤ 64+2^n := by omega
  have reg : Addr H W (64+2^n) := by
    have width : (64+2^n).log2 < n+8 := by
      apply (Nat.log2_lt (by omega)).mpr
      rw [Nat.pow_add,show 2^8 = 256 from rfl]
      omega
    exact ⟨by omega,by omega⟩
  have a₀ : Addr H W 0 := reg.down (by omega)
  have a₂ : Addr H W 2 := reg.down (by omega)
  have a₂₆ : Addr H W 26 := reg.down (by omega)
  have a₂₇ : Addr H W 27 := reg.down (by omega)
  have a₂₈ : Addr H W 28 := reg.down (by omega)
  have a₂₉ : Addr H W 29 := reg.down (by omega)
  have d : n ≤ 64+2^n := by have : n < 2^n := Nat.lt_two_pow_self; omega
  have e : offset a ≤ 64+2^n := by have := offset_lt a; omega
  let s₁ := write m 27 0
  let s₂ := write s₁ 28 (offset a)
  let s := write s₂ 29 n
  have init : Eval H W (.op (.literal 27 0)) m s₁ 1 := .op (.literal a₂₇ a₀.data)
  have copy := Eval.binary .add (m:=s₁) a₂₈ a₂₆ a₂ (reg.down e).data
    (by simp [Bin.apply,s₁,write,num,z])
  have count := Eval.binary .add (m:=s₂) a₂₉ a₀ a₂ (reg.down d).data
    (by simp [Bin.apply,s₂,s₁,write,sz,z])
  have keep (j : Nat) (hj : j < 27 ∨ 31 < j) : s j = m j := by
    simp [s,s₂,s₁,write,show j ≠ 27 by omega,show j ≠ 28 by omega,show j ≠ 29 by omega]
  obtain ⟨t,ev,out,save⟩ := scan_eval (c:=0) a ((keep 2 (by omega)).trans z)
    ((keep 3 (by omega)).trans o) ((keep 4 (by omega)).trans two)
    (by simp [s,s₂,s₁,write]) (by simp [s,s₂,write]) (write_same ..) reg room (by omega) e
  rw [Nat.zero_add] at out
  rw [show 8*n+4 = 1+(1+(1+(8*n+1))) by omega]
  exact ⟨_,init.seq (copy.seq (count.seq ev)),out,
    fun j hj => (save j hj).trans (keep j hj)⟩

theorem pop_eval (a : Mask.Addr n) (sz : m 0 = n) (z : m 2 = 0) (o : m 3 = 1)
    (two : m 4 = 2) (num : m 26 = ↑(offset a))
    (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    ∃ t l, l ≤ 12*n+6 ∧ Eval H W pop m t l ∧ t 27 = ↑(weight a) ∧
      (∀ j, j < 27 ∨ 31 < j → t j = m j) := by
  obtain ⟨t,ev,out,keep⟩ := pop_exact a sz z o two num high bits
  exact ⟨t,_,by omega,ev,out,keep⟩

end MSSC.RAM.Flow.Radix
