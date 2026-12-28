import SerialTag32.Bounded
import SerialTag32.Refinement

/-! Exact characterization of the auxiliary compiler. A bounded run
reports iff all source configurations through halt fit. Overflow and
infinite source trajectories both give silent infinite trajectories. -/
namespace SerialTag32
namespace Bounded
open FiniteControl Loop Refinement
variable {m n : Nat} {p : Source.Program m} {s : Config m} {u v : Bits}

inductive Within (p : Source.Program m) (n : Nat) : Config m → Bits → Bits → Prop where
  | halt (s : Config m) (fits : (raw s).length ≤ n) (stop : Source.step p s = none) :
      Within p n s s.left s.right
  | more {s t : Config m} {u v : Bits} (fits : (raw s).length ≤ n)
      (go : Source.step p s = some t) (tail : Within p n t u v) : Within p n s u v

theorem forget (h : Within p n s u v) : Source.Halts p s u v := by
  induction h with
  | halt s _ e => exact .halt s e
  | more _ e _ ih => exact .more e ih

theorem eventually (h : Source.Halts p s u v) :
    ∃ b, ∀ n ≥ b, Within p n s u v := by
  induction h with
  | halt s e => exact ⟨(raw s).length,fun _ l => .halt s l e⟩
  | @more s t u v e _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨max b (raw s).length,fun n l => .more (by omega) e (hb n (by omega))⟩

def Reports (w : Word) (u v : Bits) : Prop :=
  ∃ t last, t < last ∧
    (∀ i, decode (run i w) = if i = t then some (u,v) else none) ∧
    (∀ i < last, SerialTag32.step (run i w) ≠ none) ∧ run last w = [Letter.E]

def Hit (r : Routine) (bs : Banks) (u v : Bits) : Prop :=
  ∃ i, QuietFor r bs i ∧ check r (seeds r bs i) = true ∧
    ∀ data, (∀ d w, (d,w) ∈ output r (seeds r bs i) → unpack d data = w) →
      result (recover data).tail = (u,v)

theorem hit (w : Width (n+1)) (h : Within p n s u v) :
    Hit (code p n) (state n (store n s)) u v := by
  induction h with
  | halt s fits stop => exact ⟨0,by intro i hi;omega,finish p n w fits stop⟩
  | @more s t u v fits go _ ih =>
    obtain ⟨a,b⟩ := reach p n w fits go
    obtain ⟨i,q,c,d⟩ := ih
    have e (j : Nat) : seeds (code p n) (state n (store n s)) (1+j) =
        seeds (code p n) (state n (store n t)) j := by rw [combine,seeds,seeds,b]
    refine ⟨1+i,?_,by rw [e];exact c,by rw [e];exact d⟩
    intro j l
    cases j with
    | zero => exact a
    | succ j => rw [show j+1 = 1+j by omega,e]; exact q j (by omega)

theorem terminating (w : Width (n+1)) (h : Within p n s u v) :
    Reports (encode p n s) u v := by
  obtain ⟨i,q,c,d⟩ := hit w h
  obtain ⟨data,t,last,f,hout⟩ := halt _ _ (enough p n) (valid n _) i q c
  unfold encode
  refine ⟨t,last,f.later,?_,f.live,f.stop⟩
  intro j
  by_cases e : j = t
  · subst j
    simp only [decode,f.answer,Option.map_some,ite_true,d data hout]
  · have a := mt (f.unique j).mp e
    simp only [Bool.not_eq_true] at a
    simp [decode,no_marker a,e]

theorem stuck (p : Source.Program m) (n : Nat) (w : Width (n+1)) (i : Nat) :
    check (code p n) (seeds (code p n) (state n (sink n)) i) = false := by
  have a : seeds (code p n) (state n (sink n)) i = state n (sink n) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [seeds,ih,(overflow p n w).2]
  rw [a,(overflow p n w).1]

theorem no_hit (w : Width (n+1)) (h : ¬ ∃ u v, Within p n s u v) (i : Nat) :
    check (code p n) (seeds (code p n) (state n (store n s)) i) = false := by
  induction i generalizing s with
  | zero =>
    by_cases l : (raw s).length ≤ n
    · cases e : Source.step p s with
      | none => exact False.elim (h ⟨_,_,.halt _ l e⟩)
      | some t => exact (reach p n w l e).1
    · simp only [store,l,↓reduceIte]; exact stuck _ _ w _
  | succ i ih =>
    by_cases l : (raw s).length ≤ n
    · cases e : Source.step p s with
      | none => exact False.elim (h ⟨_,_,.halt _ l e⟩)
      | some t =>
        rw [show i+1=1+i by omega,combine,seeds,seeds,(reach p n w l e).2]
        apply ih
        rintro ⟨x,y,tail⟩
        exact h ⟨x,y,.more l e tail⟩
    · simp only [store,l,↓reduceIte];exact stuck _ _ w _

theorem silent (w : Width (n+1)) (h : ¬ ∃ u v, Within p n s u v) :
    Diverges (encode p n s) ∧ ∀ i, decode (run i (encode p n s)) = none := by
  have d : Diverges (encode p n s) :=
    forever _ _ (enough p n) (valid n _) (no_hit w h)
  exact ⟨d,fun i => by simp [decode,no_marker (d i).2]⟩

theorem unique {x y : Bits} (h : Source.Halts p s u v) (g : Source.Halts p s x y) :
    u = x ∧ v = y := by
  induction h with
  | halt s e =>
    cases g with
    | halt => exact ⟨rfl,rfl⟩
    | more a => rw [e] at a;contradiction
  | more a _ ih =>
    cases g with
    | halt _ e => rw [e] at a;contradiction
    | more b tail =>
      rw [a] at b
      cases b
      exact ih tail

theorem exact_budget (w : Width (n+1)) :
    Reports (encode p n s) u v ↔ Within p n s u v := by
  refine ⟨?_,terminating w⟩
  intro h
  obtain ⟨t,_,_,eq,_,_⟩ := h
  have yes : decode (run t (encode p n s)) = some (u,v) := by simp [eq]
  by_cases a : ∃ x y, Within p n s x y
  · obtain ⟨x,y,g⟩ := a
    obtain ⟨j,_,_,out,_,_⟩ := terminating w g
    rw [out] at yes
    split at yes
    · cases yes; exact g
    · contradiction
  · rw [(silent w a).2] at yes;contradiction

theorem unbounded_family (p : Source.Program m) (s : Config m) (u v : Bits) :
    Source.Halts p s u v ↔ ∃ n, Width (n+1) ∧ Reports (encode p n s) u v := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := eventually h
    have l := Nat.lt_two_pow_self (n := b)
    have w : Width (2^b - 1 + 1) := ⟨b,by omega⟩
    exact ⟨_,w,terminating w (hb _ (by omega))⟩
  · rintro ⟨n,w,g⟩
    exact forget ((exact_budget w).mp g)

theorem diverging (p : Source.Program m) (s : Config m) (w : Width (n+1))
    (h : Source.Infinite p s) :
    Diverges (encode p n s) ∧ ∀ i, decode (run i (encode p n s)) = none := by
  apply silent w
  rintro ⟨x,y,runOk⟩
  have impossible {s : Config m} (z : Source.Halts p s x y) : ¬Source.Infinite p s := by
    clear runOk h
    induction z with
    | halt s e =>
      rintro ⟨f,hf,a⟩
      have b := a 0;rw [hf,e] at b;contradiction
    | more e _ ih =>
      rintro ⟨f,hf,a⟩
      have b := a 0;rw [hf,e] at b
      exact ih ⟨fun j => f (j+1), (Option.some.inj b).symm,fun i => a (i+1)⟩
  exact impossible (forget runOk) h

end Bounded
end SerialTag32
