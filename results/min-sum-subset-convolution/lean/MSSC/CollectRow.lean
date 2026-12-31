import MSSC.CollectSum

/-! A label selects a packed tensor row. The column is determined
by its signed target at the current modulus. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle Kron FuseK RingK

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V b : Nat)
    (pos : 0 < V) (H W : Nat) (m : Mem)
    (rows : Join.Label n → Nat) (ls : List (Join.Label n))

def Available : Prop :=
  ∀ l ∈ ls,
    let ptr := b + (rows l * V + (Cyclic.key pos (AxisK.Z β k f g h p.plan.r l.1)).val)
    Addr H W ptr ∧ m ptr = ↑(DonorK.denseCount p β k f g h i V l)

section
variable {p β k f g h i V b pos H W m rows ls}

theorem Available.ptr (av : Available p β k f g h i V b pos H W m rows ls) :
    ∀ l ∈ ls, Addr H W (b+(rows l*V+(Cyclic.key pos (AxisK.Z β k f g h p.plan.r l.1)).val)) :=
  fun l hl => (av l hl).1

theorem Available.output (av : Available p β k f g h i V b pos H W m rows ls) :
    ∀ l ∈ ls, m (b+(rows l*V+(Cyclic.key pos (AxisK.Z β k f g h p.plan.r l.1)).val)) =
      ↑(DonorK.denseCount p β k f g h i V l) :=
  fun l hl => (av l hl).2

theorem Available.requests (av : Available p β k f g h i V b pos H W m rows ls) (dst : Nat) :
    ∀ e ∈ CollectK.requests p β k f g h i V dst rows ls,
      Addr H W (e.ptr b pos) ∧ m (e.ptr b pos) = ↑e.count := by
  intro e he
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
  exact av l hl

theorem Available.subset (av : Available p β k f g h i V b pos H W m rows ls)
    {ks : List (Join.Label n)} (sub : ks ⊆ ls) :
    Available p β k f g h i V b pos H W m rows ks :=
  fun l hl => av l (sub hl)

theorem Available.change (av : Available p β k f g h i V b pos H W m rows ls)
    {t : Mem} (same : ∀ l ∈ ls,
      let ptr := b + (rows l * V + (Cyclic.key pos (AxisK.Z β k f g h p.plan.r l.1)).val)
      t ptr = m ptr) :
    Available p β k f g h i V b pos H W t rows ls :=
  fun l hl => ⟨(av l hl).1,(same l hl).trans (av l hl).2⟩

end

variable {a₁ a₂ c K w d x u A B : Nat} (plan : Plan a₁ a₂ c K) (hK : 0 < K)
    (c₀ : Fin c) (z : Join.Label n → Kron.Word c d)
    (o : Join.Label n → Kron.Word (2^w) (d/K+1))

def row (l : Join.Label n) :=
  (index (paired (packWord hK c₀ (z l)) (o l))).val

def bank (x u V w d : Nat) := origin x u V + 2*needed plan w d V

theorem row_ptr (x u : Nat) (l : Join.Label n) (target : Int) :
    bank plan x u V w d + (row hK c₀ z o l * V + (Cyclic.key pos target).val) =
      DonorK.answerAddr plan x u hK c₀ pos (z l) (o l) target := rfl

theorem row_ptr_bounds (x u : Nat) (l : Join.Label n) (target : Int) :
    let first := bank plan x u V w d
    let ptr := first + (row hK c₀ z o l * V + (Cyclic.key pos target).val)
    first ≤ ptr ∧ ptr < first + needed plan w d V := by
  dsimp only
  rw [row_ptr]
  obtain ⟨lo,hi⟩ := DonorK.answerAddr_bounds plan x u hK c₀ pos (z l) (o l) target
  exact ⟨lo,by unfold bank; omega⟩

theorem requests_ptr_bounds (x u dst : Nat) :
    let first := bank plan x u V w d
    ∀ e ∈ requests p β k f g h i V dst (row hK c₀ z o) ls,
      first ≤ e.ptr first pos ∧ e.ptr first pos < first + needed plan w d V := by
  intro first e he
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp he
  exact row_ptr_bounds V pos plan hK c₀ z o x u l (AxisK.Z β k f g h p.plan.r l.1)

variable {H W m ls}

theorem available_of_out
    (last : Addr H W (origin x u V+8*needed plan w d V))
    (out : ∀ l ∈ ls,
      m (DonorK.answerAddr plan x u hK c₀ pos (z l) (o l) (AxisK.Z β k f g h p.plan.r l.1)) =
        ↑(DonorK.denseCount p β k f g h i V l)) :
    Available p β k f g h i V (bank plan x u V w d) pos H W m (row hK c₀ z o) ls := by
  intro l hl
  dsimp only
  rw [row_ptr]
  have hi := (DonorK.answerAddr_bounds plan x u hK c₀ pos (z l) (o l)
    (AxisK.Z β k f g h p.plan.r l.1)).2
  exact ⟨last.down (by omega),out l hl⟩

theorem available_of_memory {P : DonorK.Inputs (p.stage i).D a₁ a₂ w (d/K+1) d}
    {T : Tensor3 a₁ a₂ c} (sub : ls ⊆ p.keys)
    (last : Addr H W (origin x u V+8*needed plan w d V))
    (out : ∀ l ∈ p.plan.cellKeys p.field, ∀ (γ : Mask.Addr (p.stage i).D.bits)
      (z' : Kron.Word c d) (o' : Kron.Word (2^w) (d/K+1)), suffixWeight o' = A+B →
      DonorK.Realizes p i l γ P T z' o' →
      m (DonorK.answerAddr plan x u hK c₀ pos z' o' (AxisK.Z β k f g h p.plan.r l.1)) =
        ↑(DonorK.denseCount p β k f g h i V l))
    (realized : ∀ l ∈ ls, suffixWeight (o l) = A+B ∧
      ∃ γ, DonorK.Realizes p i l γ P T (z l) (o l)) :
    Available p β k f g h i V (bank plan x u V w d) pos H W m (row hK c₀ z o) ls := by
  apply available_of_out p β k f g h i V pos plan hK c₀ z o last
  intro l hl
  obtain ⟨weight,γ,ok⟩ := realized l hl
  exact out l (List.mem_filter.mp (sub hl)).1 γ _ _ weight ok

open DonorK

variable (loc : Fin (d/1+1) → Fin w → Option (Fin n))

def scalarRow := row onePos 0 (fun _ => emptyWord d) (fun l : Join.Label n => pack loc l.1)

theorem available_of_scalar (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
    (sub : ls ⊆ p.keys) (last : Addr H W (origin x u V+8*needed unitPlan w d V))
    (out : ∀ t ∈ p.plan.cellKeys p.field, ∀ η : Mask.Addr (p.stage i).D.bits,
      l.2 = t.2 → (∀ j, p.field j = true →
        pivotBit (p.stage i).D γ l j = pivotBit (p.stage i).D η t j) →
      m (answerAddr unitPlan x u onePos 0 pos (emptyWord d) (pack loc t.1)
        (AxisK.Z β k f g h p.plan.r t.1)) = ↑(denseCount p β k f g h i V t))
    (same : ∀ t ∈ ls, l.2 = t.2 ∧ ∃ η, ∀ j, p.field j = true →
      pivotBit (p.stage i).D γ l j = pivotBit (p.stage i).D η t j) :
    Available p β k f g h i V (bank unitPlan x u V w d) pos H W m (scalarRow loc) ls := by
  apply available_of_out p β k f g h i V pos unitPlan onePos 0
    (fun _ => emptyWord d) (fun t => pack loc t.1) last
  intro t ht
  obtain ⟨right,η,left⟩ := same t ht
  exact out t (List.mem_filter.mp (sub ht)).1 η right left

end MSSC.RAM.Flow.CollectK
