import ClockSpectra.Singleton
import ClockSpectra.NoneraseClosed

/-! Extract the grade of a bounded critical rule above a copying letter.
The second lower letter duplicates the copy. No nonzero spectrum of
this auxiliary table is needed. -/
namespace ClockSpectra.Extra
open Same Opposite ClockSpectra.Singleton

variable {α : Type} {P : Table α} {X B C : α} {k : Nat} {b : Shape}

private theorem unbounded (h : Together P X B C k b) (hd : b.d (parity (P X)) = 0)
    (hn : Bounded P (P X)) : False := by
  obtain ⟨N,hN⟩ := hn
  have descend (u : List α) (c : Shape) (hc : Twin P C u c)
      (bu : ∀ xs, (run P u xs).length ≤ N) :
      ∀ xs, (run P (core P C u c.m) xs).length ≤ N := by
    intro xs
    obtain ⟨ys,hy⟩ := feed_surjective P (shifts P C c.l) xs
    have hh := bu ((true ^^ c.z)::ys)
    rw [run,hc,ite_eq_left_iff.mpr (by simp),wrap,run_append,run_append,hy,
        List.length_append,List.length_append] at hh
    omega
  have grow (t : Nat) : ∃ (u : List α) (c : Shape), t < u.length ∧ Twin P C u c ∧
      c.d (parity u) = 0 ∧ ∀ xs, (run P u xs).length ≤ N := by
    induction t with
    | zero => exact ⟨_,_,h.posx,h.twin,hd,hN⟩
    | succ t ih =>
      obtain ⟨u,c,hu,hc,hd',bu⟩ := ih
      have he : digit (c.d (parity u)) = false := by rw [hd'];rfl
      have hpar : parity (core P C u c.m) = parity u := by
        rw [h.toBase.core_parity]
        rw [c.gap_parity] at he
        exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ he
      refine ⟨_,_,?_,hc.next h.toBase he,?_,descend u c hc bu⟩
      · simp [core];omega
      · rw [hpar];have := next_d _ _ he;omega
  obtain ⟨u,_,hu,_,_,bu⟩ := grow N
  exact Nat.not_le.mpr hu (bu [])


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

variable [DecidableEq α]

theorem grade (h : Base P X B C 1) (hc : (P X).count X = 2)
    (hp : 2 < (P X).length) (hbnd : Bounded P (P X)) :
    Grade (op P true (P X)) (2 - ((P X).length : Int)) := by
  let a := stripe true (P X)
  let b := stripe false (P X)
  have sa : sweep P (true ^^ false) (P X) = Singleton.unpack P X C (bins X B 1 a) := by
    rw [h.unpack];exact sweep_stripe ..
  have sb : sweep P (true ^^ true) (P X) = Singleton.unpack P X C (bins X B 1 b) := by
    rw [h.unpack];exact sweep_stripe ..
  have size : a.length + b.length = (P X).length := by
    unfold a b
    have := stripe_lengths (P X)
    omega
  have cnt : a.count X + b.count X = 2 := (stripes_count X (P X)).trans hc
  have len₀ := bins_len X B 1 a
  have len₁ := bins_len X B 1 b
  have low₀ := (bins_size X B a h.pos).2 rfl
  have low₁ := (bins_size X B b h.pos).2 rfl
  have diff : b.length = a.length + (parity (P X)).toNat := by
    unfold a b
    have := stripe_lengths (P X)
    cases he : parity (P X) <;> simp [parity] at he <;> simp <;> omega
  have pos₀ : 0 < a.length := by unfold a;have := stripe_lengths (P X);omega
  have pos₁ : 0 < b.length := by unfold b;have := stripe_lengths (P X);omega
  rcases patterns (bins X B 1 a) (bins X B 1 b) (by omega) (by omega) (by omega) with
    ⟨i,j,g,t,ha,hb⟩|⟨l,m,u,v,ha,hb⟩|⟨l,m,u,v,ha,hb⟩ <;>
    rw [ha] at sa len₀ low₀ <;> rw [hb] at sb len₁ low₁ <;>
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil] at len₀ len₁ low₀ low₁
  · let l := fun x : Bool => if x then g else i
    let u := fun x : Bool => if x then t else j
    have split : Split P X B C 1 l u := by
      refine ⟨h,fun x => ?_,?_⟩
      · cases x
        · exact sa
        · exact sb
      · simp [letters,l,u];omega
    have he : numer (parity (P X)) u = denom l := by
      simp [numer,denom,u,l]; omega
    rw [split.constant he]
    exact (Grade.unit _).reindex (by simp [letters,u,l];omega)
  · have tw : Together P X B C 1 ⟨false,l,m,u,v⟩ := by
      refine ⟨h,?_,show 0<v by omega,by omega⟩
      intro x
      cases x
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sa
      · exact sb
    have hn := fun hd => unbounded tw hd hbnd
    exact (tw.stats hn).1.reindex (by simp [Shape.size]; omega)
  · have tw : Together P X B C 1 ⟨true,l,m,u,v⟩ := by
      refine ⟨h,?_,show 0<v by omega,by omega⟩
      intro x
      cases x
      · exact sa
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sb
    have hn := fun hd => unbounded tw hd hbnd
    exact (tw.stats hn).1.reindex (by simp [Shape.size]; omega)

end ClockSpectra.Extra

namespace ClockSpectra.Extra
open Same Opposite ClockSpectra.Singleton Profile

def diverges (P : Rules) (i j : Letter) : Bool :=
  match bins i j 1 (stripe true (P i)), bins i j 1 (stripe false (P i)) with
  | [l,m,u],[v] => decide (0 < v ∧ (Shape.mk false l m u v).d (parity (P i)) = 0)
  | [v],[l,m,u] => decide (0 < v ∧ (Shape.mk true l m u v).d (parity (P i)) = 0)
  | _,_ => false

theorem divergent_aux {P : Rules} {i j : Letter} (h : Base P i j 2 1)
    (hp : 0 < (P i).length) (hd : diverges P i j = true) : ¬Bounded P (P i) := by
  have sa : sweep P (true ^^ false) (P i) =
      Singleton.unpack P i 2 (bins i j 1 (stripe true (P i))) := by
    rw [h.unpack];exact sweep_stripe ..
  have sb : sweep P (true ^^ true) (P i) =
      Singleton.unpack P i 2 (bins i j 1 (stripe false (P i))) := by
    rw [h.unpack];exact sweep_stripe ..
  unfold diverges at hd
  split at hd
  next l m u v ha hb =>
    obtain ⟨hv,he⟩ := of_decide_eq_true hd
    rw [ha] at sa
    rw [hb] at sb
    have tw : Together P i j 2 1 ⟨false,l,m,u,v⟩ := by
      refine ⟨h,?_,hv,hp⟩
      intro x
      cases x
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sa
      · exact sb
    exact unbounded tw he
  next v l m u ha hb =>
    obtain ⟨hv,he⟩ := of_decide_eq_true hd
    rw [ha] at sa
    rw [hb] at sb
    have tw : Together P i j 2 1 ⟨true,l,m,u,v⟩ := by
      refine ⟨h,?_,hv,hp⟩
      intro x
      cases x
      · exact sa
      · simpa [Singleton.unpack,wrap,core,List.append_assoc] using sb
    exact unbounded tw he
  next => contradiction

end ClockSpectra.Extra

