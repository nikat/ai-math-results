import MSSC.FlowStep

/-! A five-instruction loop to clear an output range in place.
The final cursor points one word past the range. The entry test
also handles a range of length zero. -/
namespace MSSC.RAM.Flow.Zero

def body : Cmd :=
  .seq (.op (.store 5 2))
    (.seq (.op (.add 5 5 3)) (.op (.sub 4 4 3)))

def code : Cmd := .loop 4 2 body

theorem emission : code.emit 0 =
    [.jumpLE 4 5,.store 5 2,.add 5 5 3,.sub 4 4 3,.jumpLE 2 0] := rfl

variable {H W n ptr : Nat} {m : Mem}

def updated (m : Mem) (n ptr : Nat) : Mem :=
  write (write (write m ptr 0) 5 ((ptr+1 : Nat) : Int)) 4 n

theorem updated_header (h : Scatter.Header m (n+1) ptr) (far : 8 < ptr) :
    Scatter.Header (updated m n ptr) n (ptr+1) := by
  exact ⟨by simp [updated,write,show 2 ≠ ptr by omega,h.zero],
    by simp [updated,write,show 3 ≠ ptr by omega,h.one],
    by simp [updated],by simp [updated,write]⟩

theorem body_eval (h : Scatter.Header m (n+1) ptr) (far : 8 < ptr)
    (last : Addr H W (ptr+(n+1))) (zero : Data W 0) :
    Eval H W body m (updated m n ptr) 3 := by
  have a₂ : Addr H W 2 := last.down (by omega)
  have a₃ : Addr H W 3 := last.down (by omega)
  have a₄ : Addr H W 4 := last.down (by omega)
  have a₅ : Addr H W 5 := last.down (by omega)
  have ap : Addr H W ptr := last.down (by omega)
  have step : Addr H W (ptr+1) := last.down (by omega)
  have count : Addr H W n := last.down (by omega)
  have store := Eval.store a₅ a₂ ap zero h.cursor h.zero
  let m₁ := write m ptr 0
  have advance := Eval.binary .add (m:=m₁) a₅ a₅ a₃ step.data (by
    simp [m₁,write,Bin.apply,show 5 ≠ ptr by omega,show 3 ≠ ptr by omega,h.cursor,h.one])
  let m₂ := write m₁ 5 ((ptr+1 : Nat) : Int)
  have dec := Eval.binary .sub (m:=m₂) a₄ a₄ a₃ count.data (by
    simp [m₂,m₁,write,Bin.apply,show 4 ≠ ptr by omega,show 3 ≠ ptr by omega,h.count,h.one])
  exact store.seq (advance.seq dec)

theorem eval (h : Scatter.Header m n ptr) (far : 8 < ptr)
    (last : Addr H W (ptr+n)) (zero : Data W 0) :
    ∃ t, Eval H W code m t (n*5+1) ∧ Scatter.Header t 0 (ptr+n) ∧
      (∀ j, 8 < j → t j = if ptr ≤ j ∧ j < ptr+n then 0 else m j) ∧
      (∀ j, j < 2 → t j = m j) := by
  induction n generalizing m ptr with
  | zero =>
    have a₄ : Addr H W 4 := last.down (by omega)
    refine ⟨m,.done a₄ (by simp [h.count]),h,?_,fun _ _ => rfl⟩
    intro j _
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    have a₂ : Addr H W 2 := last.down (by omega)
    have a₄ : Addr H W 4 := last.down (by omega)
    have next := updated_header h far
    have eq : ptr+1+n = ptr+(n+1) := by omega
    obtain ⟨t,rest,hdr,cell,low⟩ := ih next (by omega) (by rw [eq]; exact last)
    rw [eq] at hdr cell
    refine ⟨t,?_,hdr,?_,?_⟩
    · rw [show (n+1)*5+1 = 1+3+1+(n*5+1) by omega]
      exact .again a₄ (by rw [h.count]; omega) (body_eval h far last zero)
        a₂ (by simp [next.zero]) rest
    · intro j hj
      rw [cell j hj]
      simp only [updated,write,ite_eq_right (show j ≠ 4 by omega),
        ite_eq_right (show j ≠ 5 by omega)]
      split <;> split <;> (try split) <;> omega
    · intro j hj
      rw [low j hj]
      simp [updated,write,show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ ptr by omega]

end MSSC.RAM.Flow.Zero
