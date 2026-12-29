import ClockSpectra.Profile

/-! Exact class and cost certificates for token machines. -/
namespace ClockSpectra.Profile
open Window

/-- Tested by checking two edges per vertex. A vertex stores a production
product with a prescribed residual tail. -/
abbrev Graph := List (Word × Tail)
def closed (g : Pair) (S : Graph) : Bool := S.all fun p =>
  (root g p.1 == p.2.b) && [false,true].all fun x =>
    decide ((child g x p.1, next p.2) ∈ S)

def witnesses (g : Pair) (S : Graph) (c : Label) (d : Nat) : Bool :=
  closed g S && (tails c).all fun t => S.any fun q => decide (q.2 = t ∧ q.1.length ≤ d)

theorem closed_sound {P : Rules} (he : P 2 = []) {S : Graph}
    (h : closed (profile P) S = true) {w : Word} {t : Tail} (hw : (w,t) ∈ S) :
    Realizes P (expand P w) (tail t) := by
  have steps (u v) (hu : (u,v) ∈ S) : root (profile P) u = v.b ∧
      ∀ x, (child (profile P) x u,next v) ∈ S := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ hu)
    exact ⟨beq_iff_eq.mp a,fun x =>
      of_decide_eq_true (List.all_eq_true.mp b x (by cases x <;> simp))⟩
  let sizes := S.map (fun p => (expand P p.1).length)
  have both (xs : List Bool) : (run P (expand P w) xs).length ∈ sizes ∧
      parity (run P (expand P w) xs) = tail t xs.length := by
    induction xs generalizing w t with
    | nil =>
      refine ⟨List.mem_map.mpr ⟨(w,t),hw,rfl⟩,?_⟩
      exact (root_correct P w).trans (steps _ _ hw).1
    | cons x xs ih =>
      rw [run,child_correct he]
      have e := ih ((steps _ _ hw).2 x)
      rw [← tail_next] at e
      exact e
  refine ⟨⟨sizes.sum,fun xs => ?_⟩,fun xs => (both xs).2⟩
  have le {i : Nat} {l : List Nat} (h : i ∈ l) : i ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons x l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl|ht
      · omega
      · have := ih ht; omega
  exact le (both xs).1

def Lower (P : Rules) (c : Label) (d : Nat) : Prop :=
  ∀ t ∈ tails c, ∃ j, j ≤ d ∧ TokenLength P (tail t) j

def Upper (P : Rules) (c : Label) : Prop :=
  ∀ t, (∃ j, TokenLength P (tail t) j) → t ∈ tails c

theorem witnesses_sound {P : Rules} (he : P 2 = []) {S : Graph} {c : Label} {d : Nat}
    (h : witnesses (profile P) S c d = true) : Lower P c d := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  intro t ht
  obtain ⟨⟨w,s⟩,hw,hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h₂ _ ht)
  obtain ⟨rfl,hn⟩ : s = t ∧ w.length ≤ d := of_decide_eq_true hv
  exact ⟨_,hn,length_expand P w (closed_sound he h₁ hw)⟩

def Settled (P : Rules) (c : Label) (d : Nat) : Prop :=
  HasClass P c ∧ ∀ m, space c m → ∃ k, k ≤ 2*d+1 ∧ ProgramLength P m k

theorem settle {P : Rules} (he : P 2 = []) {c : Label} (hc : c ≠ .I) {d : Nat}
    (lo : Lower P c d) (up : Upper P c) : Settled P c d := by
  have att (m : Mask) (h : space c m) : ∃ k, k ≤ 2*d+1 ∧ ProgramLength P m k := by
    obtain ⟨⟨a,t⟩,ht,rfl⟩ := List.mem_map.mp ((mem_masks c m).mpr h)
    obtain ⟨j,hj,hu⟩ := lo t ((codes_iff hc a t).mp ht)
    rw [join]
    exact ⟨2*j+a.toNat,by cases a <;> simp <;> omega,
      (length_with_eraser he ..).mpr ⟨j,rfl,hu⟩⟩
  refine ⟨fun m => ⟨?_,fun hm => let ⟨k,_,hk⟩ := att m hm
                                (spectrum_iff_length ..).mpr ⟨k,hk⟩⟩,att⟩
  intro hm
  obtain ⟨b,hb,_⟩ := classification_three P
  obtain ⟨⟨a,t⟩,_,rfl⟩ := List.mem_map.mp ((mem_masks b m).mpr ((hb m).mp hm))
  have ht := (suffix_member_iff P (tail t)).mp ⟨_,hm,by rw [join]; rfl⟩
  exact (space_read c _).mpr ((mem_codes c _).mp ((codes_iff hc _ t).mpr (up t ht)))

end ClockSpectra.Profile
