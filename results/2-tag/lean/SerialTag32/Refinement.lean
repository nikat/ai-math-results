import SerialTag32.Codec
import SerialTag32.Loop

/-! A sufficient local obligation for compiling a two-stack program.
The proof does not assume a bound on the number of routine iterations
per instruction. A nonterminal instruction must use at least one. -/
namespace SerialTag32
namespace Refinement
open Stacks Loop
variable {ι : Type} {p : ι → Source.Instr ι} {r : Routine}

def QuietFor (r : Routine) (bs : Banks) (n : Nat) : Prop :=
  ∀ i < n, check r (seeds r bs i) = false

theorem combine (r : Routine) (bs : Banks) (n m : Nat) :
    seeds r bs (n+m) = seeds r (seeds r bs n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,seeds,ih,seeds]

theorem chain {b : Banks} {n m : Nat} (h : QuietFor r b n)
    (g : QuietFor r (seeds r b n) m) : QuietFor r b (n+m) := by
  intro i hi
  by_cases e : i < n
  · exact h i e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [combine]
  exact g k (by omega)

def Reaches (r : Routine) (bs : Banks) (f : Frame ι) : Prop :=
  ∃ n, QuietFor r bs n ∧ check r (seeds r bs n) = true ∧
    ∃ t k extra, output r (seeds r bs n) = Codec.banks t k f ++ extra

def Ends (r : Routine) (bs : Banks) (u v : Bits) :=
  ∃ f : Frame Unit, well f ∧ (read f).left = u ∧ (read f).right = v ∧ Reaches r bs f

theorem forget {f : Frame ι} {bs : Banks} (h : well f) (a : Reaches r bs f) :
    Ends r bs (read f).left (read f).right :=
  ⟨⟨(),f.cap,f.slots⟩,h,rfl,rfl,a⟩

theorem prepend {bs : Banks} {n : Nat} {u v : Bits} (quiet : QuietFor r bs n)
    (done : Ends r (seeds r bs n) u v) : Ends r bs u v := by
  obtain ⟨f,h,a,b,m,q,c,out⟩ := done
  exact ⟨f,h,a,b,n+m,chain quiet q,by rw [combine];exact c,by rw [combine];exact out⟩

/-- The two control obligations are checked only at well-formed frames.
'Rep' can hide the control head, toggle bits and scratch contents. -/
structure Implements (p : ι → Source.Instr ι) (r : Routine)
    (Rep : Frame ι → Banks → Prop) : Prop where
  advance : ∀ f bs, well f → Rep f bs → ∀ g, move p f = some g →
    ∃ n, 0 < n ∧ QuietFor r bs n ∧ Rep g (seeds r bs n)
  report : ∀ f bs, well f → Rep f bs → move p f = none → Reaches r bs f

variable {Rep : Frame ι → Banks → Prop}

theorem next_frame {f : Frame ι} {s : Source.State ι}
    (h : well f) (e : Source.step p (read f) = some s) :
    ∃ g, move p f = some g ∧ well g ∧ read g = s := by
  obtain ⟨a,b⟩ := simulate p f h
  rw [e] at a
  cases z : move p f with
  | none => rw [z] at a; contradiction
  | some g =>
    rw [z, Option.map_some] at a
    exact ⟨g,rfl,b _ z,Option.some.inj a⟩

theorem finite (impl : Implements p r Rep) {s : Source.State ι} {u v : Bits}
    (h : Source.Halts p s u v) {f : Frame ι} {bs : Banks}
    (wf : well f) (rep : Rep f bs) (e : read f = s) : Ends r bs u v := by
  induction h generalizing f bs with
  | halt s stop =>
    subst s
    have a := (simulate p f wf).1
    rw [stop] at a
    exact forget wf (impl.report f bs wf rep (by simpa using a))
  | more step _ ih =>
    rw [← e] at step
    obtain ⟨g,m,w,eq⟩ := next_frame wf step
    obtain ⟨n,_,q,hg⟩ := impl.advance _ _ wf rep _ m
    exact prepend q (ih w hg eq)

theorem infinite (impl : Implements p r Rep) (tr : Nat → Source.State ι)
    (go : ∀ j, Source.step p (tr j) = some (tr (j+1))) (i : Nat)
    {f : Frame ι} {bs : Banks} (wf : well f) (rep : Rep f bs) (j : Nat)
    (eq : read f = tr j) : check r (seeds r bs i) = false := by
  induction i using Nat.strongRecOn generalizing f bs j with
  | ind i ih =>
    have step := go j
    rw [← eq] at step
    obtain ⟨g,m,w,e⟩ := next_frame wf step
    obtain ⟨n,pos,q,hg⟩ := impl.advance _ _ wf rep _ m
    by_cases h : i < n
    · exact q i h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [hk,combine]
    exact ih k (by omega) w hg (j+1) e

def Correct (p : ι → Source.Instr ι) (s : Source.State ι) (w : Word) : Prop :=
  (∀ u v, Source.Halts p s u v → Codec.Exact w u v) ∧
  (Source.Infinite p s → Diverges w ∧ ∀ i, Codec.decode (run i w) = none)

/-- Conditional on a single-instruction implementation and the initial
bank representation. All quantification over run lengths is discharged. -/
theorem lift (impl : Implements p r Rep) (s : Source.State ι)
    (bs : Banks) (rep : Rep (init s) bs) (valid : Packet.Valid bs)
    (k : Nat) (len : r.body.length + 2 ≤ 2^k) :
    Correct p s (initial r k bs) := by
  obtain ⟨w,e⟩ := begin_ok s
  constructor
  · intro u v h
    obtain ⟨f,wf,a,b,n,q,test,t,z,extra,out⟩ := finite impl h w rep e
    obtain ⟨data,time,last,finish,readout⟩ := halt r k len valid n q test
    rw [out] at readout
    rw [← a,← b]
    exact Codec.correct finish t z f wf extra readout
  · rintro ⟨tr,base,go⟩
    have d := forever r k len valid (fun i =>
      infinite impl tr go i w rep 0 (e.trans base.symm))
    exact ⟨d,Codec.silent d⟩

end Refinement
end SerialTag32
