import ClockSpectra.SingletonTwin

/-! Parsing the two weighted stripes with no bound on their lengths.
A source marker separates successive totals of lower shifts. -/
namespace ClockSpectra.Singleton
open Same Opposite

variable {α : Type} [DecidableEq α] {P : Table α} {X B C : α} {k : Nat}

def bins (X B : α) (k : Nat) : List α → List Nat
  | [] => [0]
  | a :: w =>
    if a = X then 0 :: bins X B k w
    else match bins X B k w with
      | [] => []
      | n::ns => ((if a = B then k else 1) + n) :: ns

def unpack (P : Table α) (X C : α) : List Nat → List α
  | [] => []
  | [n] => shifts P C n
  | n :: m :: ns => shifts P C n ++ P X ++ unpack P X C (m::ns)

theorem bins_len (X B : α) (k : Nat) (w : List α) :
    (bins X B k w).length = w.count X + 1 := by
  induction w with
  | nil => simp [bins]
  | cons a w ih =>
    rw [bins,List.count_cons]
    split
    next he => simp [he,ih]
    next he =>
      cases hn : bins X B k w with
      | nil => rw [hn] at ih; simp at ih
      | cons n ns => rw [hn] at ih;simpa [he] using ih

theorem bins_size (X B : α) (w : List α) (hk : 0 < k) :
    w.length ≤ (bins X B k w).sum + w.count X ∧
    (k = 1 → w.length = (bins X B k w).sum + w.count X) := by
  induction w with
  | nil => simp [bins]
  | cons a w ih =>
    rw [bins,List.count_cons,List.length_cons]
    split
    next he => simp [he];omega
    next he =>
      cases hn : bins X B k w with
      | nil => have := bins_len X B k w;rw [hn] at this;simp at this
      | cons n ns =>
        rw [hn] at ih
        have hx : (a == X) = false := by simp [he]
        simp only [hx,Bool.false_eq_true,ite_false,List.sum_cons] at ih ⊢
        split <;> omega

theorem Base.unpack (h : Base P X B C k) (w : List α) :
    Singleton.unpack P X C (bins X B k w) = w.flatMap P := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [bins,List.flatMap_cons,← ih]
    have hl := bins_len X B k w
    cases hn : bins X B k w with
    | nil => rw [hn] at hl;simp at hl
    | cons n ns =>
      split
      next he => subst a; simp [Singleton.unpack,shifts]
      next he =>
        have eq : shifts P C (if a = B then k else 1) = P a := by
          by_cases ha : a = B
          · subst a;simp [h.lower]
          · have hc := ((h.cover a).resolve_left he).resolve_left ha
            rw [ite_eq_right_iff.mpr (fun e => (ha e).elim),hc]
            simp [shifts]
        cases ns <;> simp only [Singleton.unpack,shifts_add,eq,List.append_assoc]

theorem stripes_count (X : α) (w : List α) :
    (stripe true w).count X + (stripe false w).count X = w.count X := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [stripe,List.count_cons];omega

def label (r : Bool) (k : Nat) : List Nat → List Nat → Label
  | [a,b], [c,d] => splitClass r (fun x => if x then c else a) (fun x => if x then d else b) k
  | [l,m,u], [v] => twinClass r ⟨false,l,m,u,v⟩ k
  | [v], [l,m,u] => twinClass r ⟨true,l,m,u,v⟩ k
  | _, _ => .I

def choose (P : Table α) (X B : α) (k : Nat) :=
  label (parity (P X)) k (bins X B k (stripe true (P X))) (bins X B k (stripe false (P X)))


private theorem patterns (p q : List Nat) (hp : 0 < p.length) (hq : 0 < q.length)
    (hs : p.length + q.length = 4) :
    (∃ a b c d, p=[a,b] ∧ q=[c,d]) ∨ (∃ l m u v, p=[l,m,u] ∧ q=[v]) ∨
      (∃ l m u v, p=[v] ∧ q=[l,m,u]) := by
  have one (v : List Nat) (h : v.length = 1) : ∃ i, v=[i] := by
    cases v with
    | nil => contradiction
    | cons i v => exact ⟨i,by simpa using h⟩
  have two (v : List Nat) (h : v.length = 2) : ∃ i j, v=[i,j] := by
    cases v with
    | nil => contradiction
    | cons i v =>
      obtain ⟨j,rfl⟩ := one v (by simp at h;omega)
      exact ⟨_,_,rfl⟩
  have three (v : List Nat) (h : v.length = 3) : ∃ i j k, v=[i,j,k] := by
    cases v with
    | nil => contradiction
    | cons i v =>
      obtain ⟨j,k,rfl⟩ := two v (by simp at h;omega)
      exact ⟨_,_,_,rfl⟩
  rcases (show p.length=2 ∨ p.length=3 ∨ p.length=1 by omega) with h|h|h
  · obtain ⟨a,b,e⟩ := two p h
    obtain ⟨c,d,f⟩ := two q (by omega)
    exact .inl ⟨a,b,c,d,e,f⟩
  · obtain ⟨a,b,c,e⟩ := three p h
    obtain ⟨d,f⟩ := one q (by omega)
    exact .inr (.inl ⟨a,b,c,d,e,f⟩)
  · obtain ⟨a,b,c,e⟩ := three q (by omega)
    obtain ⟨d,f⟩ := one p h
    exact .inr (.inr ⟨a,b,c,d,f,e⟩)

omit [DecidableEq α] in
private theorem choose_split {l u : Bool → Nat} (h : Split P X B C k l u)
    (hs : k=1 → (P X).length = letters l u + 2) :
    HasClass P (splitClass (parity (P X)) l u k) ∧
      (k=1 → splitClass (parity (P X)) l u k = .I) := by
  refine ⟨h.classify,fun he => ?_⟩
  have len := hs he
  have pos := h.lower_pos
  subst k
  unfold splitClass
  split
  next hn =>
    have con := (reflect_iff ..).mp hn
    unfold letters at len
    unfold condition at con
    cases hr : parity (P X) <;> simp [hr] at con <;> simp [parity] at hr <;> omega
  next =>
    split
    next hn =>
      have hh := hn.2
      simp at hh
      omega
    next => rfl

theorem Base.correct (h : Base P X B C k) (hc : (P X).count X = 2)
    (hp : 2 < (P X).length) :
    HasClass P (choose P X B k) ∧ (k=1 → choose P X B k = .I) := by
  let a := stripe true (P X)
  let b := stripe false (P X)
  have sa : sweep P (true ^^ false) (P X) = Singleton.unpack P X C (bins X B k a) := by
    rw [h.unpack];exact sweep_stripe ..
  have sb : sweep P (true ^^ true) (P X) = Singleton.unpack P X C (bins X B k b) := by
    rw [h.unpack];exact sweep_stripe ..
  have size : a.length + b.length = (P X).length := by
    unfold a b
    have := stripe_lengths (P X)
    omega
  have cnt : a.count X + b.count X = 2 := (stripes_count X (P X)).trans hc
  have len₀ := bins_len X B k a
  have len₁ := bins_len X B k b
  have low₀ := bins_size X B a h.pos
  have low₁ := bins_size X B b h.pos
  have pos₀ : 0 < a.length := by unfold a;have := stripe_lengths (P X);omega
  have pos₁ : 0 < b.length := by unfold b;have := stripe_lengths (P X);omega
  change HasClass P (label (parity (P X)) k (bins X B k a) (bins X B k b)) ∧
    (k=1 → label (parity (P X)) k (bins X B k a) (bins X B k b) = .I)
  rcases patterns (bins X B k a) (bins X B k b) (by omega) (by omega) (by omega) with
    ⟨i,j,g,t,ha,hb⟩|⟨l,m,u,v,ha,hb⟩|⟨l,m,u,v,ha,hb⟩ <;>
    rw [ha] at sa len₀ low₀ ⊢ <;> rw [hb] at sb len₁ low₁ ⊢ <;>
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil] at len₀ len₁ low₀ low₁
  · let l := fun x : Bool => if x then g else i
    let u := fun x : Bool => if x then t else j
    have split : Split P X B C k l u := by
      refine ⟨h,fun x => ?_,?_⟩
      · cases x
        · exact sa
        · exact sb
      · simp [letters,l,u];omega
    exact choose_split split (by intro hk;simp [letters];omega)
  · have tw : Together P X B C k ⟨false,l,m,u,v⟩ := by
      refine ⟨h,?_,show 0<v by omega,by omega⟩
      intro x
      cases x
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sa
      · exact sb
    exact ⟨tw.classify,fun h₁ => by simp [label,twinClass,h₁]⟩
  · have tw : Together P X B C k ⟨true,l,m,u,v⟩ := by
      refine ⟨h,?_,show 0<v by omega,by omega⟩
      intro x
      cases x
      · exact sa
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sb
    exact ⟨tw.classify,fun h₁ => by simp [label,twinClass,h₁]⟩

end ClockSpectra.Singleton
