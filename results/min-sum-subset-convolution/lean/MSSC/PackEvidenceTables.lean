import MSSC.PackEvidenceJob

/-! Keep one output bank per role and digit. Visit banks from
high addresses to low addresses so each call may reuse its entire
temporary interval. The number of banks is an absolute constant. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering

variable {g : Nat} {I : Type} {S : Scope I} {q : I → Tape g}
    {start : Nat} {reserve duration : Nat → Nat} {dest : I → Nat}

def Tables (q : I → Tape g) (N dest : I → Nat) (out : I → Mem) (jobs : List Job) : Prop :=
  ∀ a ∈ jobs, ∃ k, k < jobs.length ∧ ∃ f, Thin N f ∧
    (∀ i j, j < 2^(q i).n → out i (dest i + k*2^(q i).n + j) = f i j) ∧
    ∀ i j, 0 < f i j ↔ collects (q i) a j

theorem Bank.tables (bank : Bank start reserve duration)
    (h : Live S q) (large : ∀ i, start ≤ (q i).n) (pos : ∀ i, 0 < (q i).n)
    (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (room : ∀ i, S.h i + reserve (q i).n ≤ dest i)
    (jobs : List Job) {H : I → Nat}
    (cap : ∀ i, dest i + jobs.length * 2^(q i).n ≤ H i) :
    ∃ out, Write (S.grow H) out (fun i => 2^(q i).n + 2*duration (q i).n) ∧
      (∀ i j, j < S.h i → out i j = S.data i j) ∧ Tables q S.n dest out jobs := by
  induction jobs generalizing dest with
  | nil =>
    exact ⟨_,(Write.skip (S.grow H)).mono fun _ => Nat.zero_le _,
      fun _ _ _ => rfl,fun _ mem => False.elim (List.not_mem_nil mem)⟩
  | cons a rest ih =>
    let next := fun i => dest i + 2^(q i).n
    have fit (i : I) : next i + rest.length * 2^(q i).n ≤ H i := by
      have b := cap i
      rw [List.length_cons,Nat.succ_mul] at b
      unfold next
      omega
    obtain ⟨mid,prev,kept,stored⟩ := ih (addr.add h.count)
      (fun i => Nat.le_trans (room i) (Nat.le_add_right ..)) fit
    let D := S.update mid
    let ref : Borrow S D id :=
      ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,kept⟩,fun _ => rfl⟩
    obtain ⟨f,act,ok⟩ := bank.job h large pos base addr reg zero room a
    have e (i : I) (j : Nat) (hj : j < 80) : D.data i j = 0 :=
      (kept i j (Nat.lt_of_lt_of_le hj (reg i))).trans (zero i j hj)
    have low (i : I) : S.h i ≤ dest i := Nat.le_trans (Nat.le_add_right ..) (room i)
    obtain ⟨out,run,frame,get,_⟩ := Increment.collect (S:=D) (H:=H)
      (base.grow ref.toExtends) (addr.grow ref.toExtends) (h.count.grow ref.toExtends)
      reg e low (fun i => Nat.le_trans (Nat.le_add_right ..) (fit i)) (act.borrow ref)
    refine ⟨out,prev.comp run,fun i j hj => (frame i j (.inl hj)).trans (kept i j hj),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · refine ⟨0,by simp,f,act.width,?_,fun i j => (ok i j).2⟩
      intro i j lt
      rw [Nat.zero_mul,Nat.add_zero]
      exact get i j lt
    · obtain ⟨k,lt,u,small,atSlot,test⟩ := stored b mem
      refine ⟨k+1,by simpa using lt,u,small,?_,test⟩
      intro i j hj
      rw [Nat.succ_mul,frame i _ (.inr (by simp only [id];omega))]
      change mid i _ = _
      rw [show dest i + (k * 2^(q i).n + 2^(q i).n) + j =
          (dest i + 2^(q i).n) + k * 2^(q i).n + j by omega]
      exact atSlot i j hj

end MSSC.Edition2.Evidence
