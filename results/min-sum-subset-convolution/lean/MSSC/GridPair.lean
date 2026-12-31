import MSSC.GridBuild
import MSSC.GridFinish

/-! Both input streams are materialized above the resident data.
The last three words supply the readout and power registers. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

variable {sp len : Nat} {G : Grid p n} {F : Grid q n}

def header (G : Grid p n) (F : Grid q n) (a l r : Nat) :=
  G.header ++ F.header ++ [a,l,r]

def pair := Cmd.seq (build 4 5) (.seq (build 6 7) finish)

theorem pair_eval (zero : m 2 = 0) (one : m 3 = 1) (ptr : m 22 = h)
    (lo : 80 ≤ h) (hi : h+13 ≤ y) (tape : QuotaK.Tape m h (header G F a k r))
    (left : Image H W L w y m G) (right : Image H W L w y m F)
    (sep : G.stop ≤ F.z) (fa : Data W (a : Int)) (fl : Data W (k : Int))
    (fr : Data W (r : Int)) :
    ∃ t, Eval H W pair m t (G.work+(F.work+5)) ∧
      Source t H W G.z 4 5 L w G.items ∧ Source t H W F.z 6 7 L w F.items ∧
      t 24 = a ∧ t 25 = k ∧ t 29 = r ∧
      (∀ j, (j < 4 ∨ j = 8 ∨ j = 9 ∨ 29 < j) → j < y → t j = m j) := by
  have bound := left.out
  have bound' := right.out
  have far := left.far
  unfold Grid.stop at far
  rw [header,List.append_assoc,ShiftK.tape_append_iff,ShiftK.tape_append_iff] at tape
  obtain ⟨first,second,third⟩ := tape
  obtain ⟨s,step,h₁,src,keep⟩ :=
    build_eval zero one ptr lo (far.down (by omega)) first left (sp:=4) (len:=5)
      (by decide) (by decide) (by decide)
  have same (j : Nat) (hj : j < 4 ∨ 80 ≤ j) (hr : j < y) :=
    keep j (by omega) (by omega) (by omega) (.inl (by omega))
  have s₀ := (same 2 (by decide) (by omega)).trans zero
  have s₁ := (same 3 (by decide) (by omega)).trans one
  have data : QuotaK.Tape s (h+5) F.header := by
    apply QuotaK.tape_congr second
    intro j hj hr
    change h+5 ≤ j at hj
    change j < h+5+5 at hr
    exact same j (by omega) (by omega)
  have ready := right.change (t:=s) (fun j hj =>
    same j (.inr (right.range hj).1) (right.range hj).2)
  obtain ⟨v,step',h₂,src',keep'⟩ :=
    build_eval s₀ s₁ h₁ (by omega) (far.down (by omega)) data ready (sp:=6) (len:=7)
      (by decide) (by decide) (by decide)
  have same' (j : Nat) (hj : j < 4 ∨ 80 ≤ j) (hr : j < y) :=
    keep' j (by omega) (by omega) (by omega) (.inl (by omega))
  have final : QuotaK.Tape v (h+5+5) [a,k,r] := by
    apply QuotaK.tape_congr third
    intro j hj hr
    change h+5+5 ≤ j at hj
    change j < h+5+5+3 at hr
    exact (same' j (by omega) (by omega)).trans (same j (by omega) (by omega))
  obtain ⟨t,exit,ptr',len',pow,save⟩ :=
    finish_eval h₂ ((same' 3 (by decide) (by omega)).trans s₁) final
      (by omega) (far.down (by omega)) fa fl fr
  refine ⟨_,step.seq (step'.seq exit),?_,?_,ptr',len',pow,?_⟩
  · refine ⟨(save _ (by decide) (by decide) (by decide) (by decide)).trans
        ((keep' _ (by decide) (by decide) (by decide) (.inl (by omega))).trans src.1),
      (save _ (by decide) (by decide) (by decide) (by decide)).trans
        ((keep' _ (by decide) (by decide) (by decide) (.inl (by omega))).trans src.2.1),
      src.2.2.1,src.2.2.2.1,stream_congr src.2.2.2.2.1 ?_,src.2.2.2.2.2⟩
    intro j hj hr
    rw [Grid.size] at hr
    unfold Grid.stop at sep
    exact (save _ (by omega) (by omega) (by omega) (by omega)).trans
      (keep' j (by omega) (by omega) (by omega) (.inl (by omega)))
  · apply src'.change (by decide) (by decide)
    intro j hj
    exact save _ (by omega) (by omega) (by omega) (by omega)
  · intro j hj hr
    rw [save j (by omega) (by omega) (by omega) (by omega),
      keep' j (by omega) (by omega) (by omega) (.inl (by omega)),
      keep j (by omega) (by omega) (by omega) (.inl (by omega))]

end MSSC.RAM.Flow.GridK
