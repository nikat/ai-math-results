import MSSC.PackPointer

/-! Mutation of a logical array. The cost parameter is the number
of elementary records to be handled. The polynomial envelope pays for
index calculations and counter maintenance. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I}

def Scope.update (S : Scope I) (d : I → Mem) : Scope I := {S with data := d}

structure Change (r b : Nat) (d : Mem) (m t : Mem) : Prop where
  regs : ∀ j, j < r → t j = m j
  heap : ∀ j, t (b+j) = d j

theorem Change.source {P : Ports S} {b : Nat} {x : I} {d : I → Mem} {m t : Mem}
    (h : Change P.r b (d x) m t) (old : Source P b x m) :
    Source (S:=(S.update d)) ⟨P.get,P.r,P.low⟩ b x t :=
  ⟨fun j => (h.regs _ (P.low j)).trans (old.regs j),h.heap⟩

def Transform (P : Ports S) (b : Nat) (d : I → Mem) (T : I → Nat)
    (c : Cmd) (W : I → Nat) :=
  ∀ x m, Source P b x m →
    ∃ t l, l ≤ W x * (T x+1) ∧ Eval (b+S.h x) (W x) c m t l ∧
      Change P.r b (d x) m t

def Write (S : Scope I) (d : I → Mem) (T : I → Nat) :=
  ∀ (P : Ports S), ∃ R, P.r < R ∧ ∀ b, R ≤ b →
    ∃ (c : Cmd) (W : I → Nat), Poly S.n W ∧ Transform P b d T c W

theorem Reads.store {v : I → Int} {k : I → Nat} (h : Reads S k)
    (inside : ∀ x, k x < S.h x) (value : Read S v) :
    Write S (fun x => write (S.data x) (k x) (v x)) (fun _ => 0) := by
  intro P
  obtain ⟨i,hi,run⟩ := h.pointer P
  obtain ⟨j,hj,next⟩ := value (P.up 1)
  change P.r+1 < j at hj
  refine ⟨max i j,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨e,G,hG,eu⟩ := next b (by omega)
  refine ⟨.seq c (.seq e (.op (.store P.r (P.r+1)))),
    fun x => F x+G x+(b+3),(hF.add hG).add (Poly.const _ _),?_⟩
  intro x m hm
  let W := F x+G x+(b+3)
  obtain ⟨u,l,le,a1,h1,r1⟩ := (ev x).2 m hm
  obtain ⟨t,k',ke,a2,h2,r2⟩ := (eu x).2 u ((hm.kept h1).up 1)
  have v1 : t P.r = ↑(b+k x : Nat) := (h2 P.r (.inl (Nat.lt_succ_self _))).trans r1
  have slot : Addr (b+S.h x) W (P.r+1) := reg_room (by unfold W; omega) (by omega)
  have dst := slot.down (Nat.le_succ _)
  have addr : (t P.r).toNat = b+k x := by rw [v1,Int.toNat_natCast]
  have ptr : Addr (b+S.h x) W (t P.r).toNat := by
    rw [addr]
    exact ⟨by have := inside x; omega,(ev x).1.mono (by unfold W; omega)⟩
  change t (P.r+1) = v x at r2
  have good : Data W (t (P.r+1)) := r2.symm ▸ (eu x).1.mono (by unfold W; omega)
  have keep := h1.trans (h2.lower (Nat.le_succ _))
  refine ⟨_,l+(k'+1),by dsimp; omega,
    (a1.mono (Nat.le_refl _) (show F x ≤ W by unfold W; omega)).seq
      ((a2.mono (Nat.le_refl _) (show G x ≤ W by unfold W; omega)).seq
      (.op (.store dst slot ptr good))),?_,?_⟩
  · intro i lt
    rw [write_other (by omega)]
    exact keep i (.inl lt)
  · intro i
    rw [addr,r2]
    simp only [write,Nat.add_left_cancel_iff,(hm.kept keep).heap]

end MSSC.Edition2
