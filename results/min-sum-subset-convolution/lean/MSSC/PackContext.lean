import MSSC.PackStore

/-! Restriction of instance domains and introduction of protected
local variables. A variable is a compile-time register. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I J : Type} {S : Scope I} {v : I → Int} {k : I → Nat}

def Scope.pre (S : Scope I) (f : J → I) : Scope J :=
  ⟨fun x => S.n (f x),fun x => S.h (f x),fun x => S.data (f x),S.Vars,
    fun x => S.arg (f x)⟩

def Scope.bind (S : Scope I) (v : I → Int) : Scope I :=
  ⟨S.n,S.h,S.data,Option S.Vars,fun x j => j.elim (v x) (S.arg x)⟩

theorem Read.pre (h : Read S v) (f : J → I) :
    Read (S.pre f) (fun y => v (f y)) := by
  intro P
  obtain ⟨i,hi,run⟩ := h ⟨P.get,P.r,P.low⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  refine ⟨c,fun y => F (f y),small.pre f,?_⟩
  intro y
  exact ⟨(ev (f y)).1,fun m hm => (ev (f y)).2 m ⟨hm.regs,hm.heap⟩⟩

theorem Read.bind (h : Read S v) (w : I → Int) :
    Read (S.bind w) v := by
  intro P
  obtain ⟨i,hi,run⟩ := h ⟨fun j => P.get (some j),P.r,fun _ => P.low _⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  refine ⟨c,F,small,?_⟩
  intro x
  exact ⟨(ev x).1,fun m hm => (ev x).2 m ⟨fun j => hm.regs (some j),hm.heap⟩⟩

theorem Read.short (h : Read S v) : Short S.n v := by
  obtain ⟨i,_,run⟩ := h ⟨fun _ => 0,1,fun _ => Nat.zero_lt_one⟩
  obtain ⟨_,_,small,ev⟩ := run i (Nat.le_refl _)
  exact small.le fun x => (ev x).1

theorem Read.bound_arg (S : Scope I) (small : Short S.n v) :
    Read (S.bind v) v := Read.argument (S:=S.bind v) none small

theorem Reads.pre (h : Reads S k) (f : J → I) :
    Reads (S.pre f) (fun y => k (f y)) := Read.pre h f

theorem Reads.bind (h : Reads S k) (w : I → Int) :
    Reads (S.bind w) k := Read.bind h w

theorem Reads.short (h : Reads S k) : Short S.n (fun x => k x) := Read.short h

theorem Reads.congr {v : I → Nat} (h : Reads S k) (eq : ∀ x, k x = v x) : Reads S v :=
  (funext eq : k = v) ▸ h

theorem Write.pre {d : I → Mem} {T : I → Nat} (h : Write S d T) (f : J → I) :
    Write (S.pre f) (fun y => d (f y)) (fun y => T (f y)) := by
  intro P
  obtain ⟨i,hi,run⟩ := h ⟨P.get,P.r,P.low⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  exact ⟨c,fun y => F (f y),small.pre f,
    fun y m hm => ev (f y) m ⟨hm.regs,hm.heap⟩⟩

theorem Write.bind {d : I → Mem} {T : I → Nat} (h : Write S d T) (w : I → Int) :
    Write (S.bind w) d T := by
  intro P
  obtain ⟨i,hi,run⟩ := h ⟨fun j => P.get (some j),P.r,fun _ => P.low _⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  exact ⟨c,F,small,fun x m hm => ev x m ⟨fun j => hm.regs (some j),hm.heap⟩⟩

end MSSC.Edition2
