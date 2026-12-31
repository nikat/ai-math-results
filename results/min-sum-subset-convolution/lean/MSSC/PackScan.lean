import MSSC.PackFold

/-! Read-only computations with a non-polynomial number of steps.
The price is separate from the polynomial envelope controlling word
width and per-record work. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I J : Type} {S : Scope I} {v w : I → Int} {T U V : I → Nat}

def Evaluates (P : Ports S) (b : Nat) (v : I → Int) (T : I → Nat) (c : Cmd) (W : I → Nat) :=
  ∀ x, Data (W x) (v x) ∧ ∀ m, Source P b x m →
    ∃ t l, l ≤ W x*(T x+1) ∧ Eval (b+S.h x) (W x) c m t l ∧
      Keep P.r b m t ∧ t P.r = v x

def Scan (S : Scope I) (v : I → Int) (T : I → Nat) : Prop :=
  ∀ (P : Ports S), ∃ R, P.r < R ∧ ∀ b, R ≤ b →
    ∃ (c : Cmd) (W : I → Nat), Poly S.n W ∧ Evaluates P b v T c W

theorem Scan.congr (h : Scan S v T) (eq : ∀ x, v x = w x) : Scan S w T :=
  (funext eq : v = w) ▸ h

theorem Scan.short (h : Scan S v T) : Short S.n v := by
  obtain ⟨i,_,run⟩ := h ⟨fun _ => 0,1,fun _ => Nat.zero_lt_one⟩
  obtain ⟨_,_,small,ev⟩ := run i (Nat.le_refl _)
  exact small.le fun x => (ev x).1

theorem Scan.pre (h : Scan S v T) (f : J → I) :
    Scan (S.pre f) (fun y => v (f y)) (fun y => T (f y)) := by
  intro P
  obtain ⟨i,hi,run⟩ := h ⟨P.get,P.r,P.low⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  refine ⟨c,fun y => F (f y),small.pre f,?_⟩
  intro y
  exact ⟨(ev (f y)).1,fun m hm => (ev (f y)).2 m ⟨hm.regs,hm.heap⟩⟩

theorem Scan.bind (h : Scan S v T) (u : I → Int) :
    Scan (S.bind u) v T := by
  intro P
  obtain ⟨i,hi,run⟩ := h ⟨fun j => P.get (some j),P.r,fun _ => P.low _⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  refine ⟨c,F,small,?_⟩
  intro x
  exact ⟨(ev x).1,fun m hm => (ev x).2 m ⟨fun j => hm.regs (some j),hm.heap⟩⟩

theorem Scan.reprice (a : Scan S v T) (small : Poly S.n V)
    (le : ∀ x, T x ≤ V x * (U x+1)) : Scan S v U := by
  intro P
  obtain ⟨R,hR,ev⟩ := a P
  refine ⟨R,hR,?_⟩
  intro b hb
  obtain ⟨c,F,cost,run⟩ := ev b hb
  refine ⟨c,fun x => F x*(V x+1),cost.mul (small.add (Poly.const _ 1)),?_⟩
  intro x
  have more : F x ≤ F x*(V x+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨(run x).1.mono more,?_⟩
  intro m hm
  obtain ⟨t,l,le',work,ok⟩ := (run x).2 m hm
  refine ⟨t,l,Nat.le_trans le' ?_,work.mono (Nat.le_refl _) more,ok⟩
  dsimp
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.succ_mul]
  have := le x
  omega

theorem Scan.mono (a : Scan S v T) (le : ∀ x, T x ≤ U x) : Scan S v U :=
  a.reprice (Poly.const S.n 1) fun x => by
    simp only [Nat.one_mul]
    exact Nat.le_trans (le x) (Nat.le_succ _)

theorem Read.scan (a : Read S v) : Scan S v (fun _ => 0) := by
  simpa only [Scan,Read,Computes,Evaluates,Nat.zero_add,Nat.mul_one] using a

theorem Scan.read (h : Scan S v T) (small : Poly S.n T) : Read S v := by
  have a : Scan S v (fun _ => 0) := h.reprice small fun _ => by simp
  simpa only [Scan,Read,Computes,Evaluates,Nat.zero_add,Nat.mul_one] using a

end MSSC.Edition2
