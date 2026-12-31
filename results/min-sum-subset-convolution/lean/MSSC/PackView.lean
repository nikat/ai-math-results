import MSSC.PackCompose

/-! Reindexing and extending an expression environment while
preserving the logical array and all existing scalar variables. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I J K : Type} {S : Scope I} {D : Scope J} {E : Scope K}
    {p : J → I} {q : K → J}

structure View (S : Scope I) (D : Scope J) (p : J → I) where
  var : S.Vars → D.Vars
  arg : ∀ x a, D.arg x (var a) = S.arg (p x) a
  size : ∀ x, D.n x = S.n (p x)
  high : ∀ x, D.h x = S.h (p x)
  data : ∀ x, D.data x = S.data (p x)

def View.trans (h : View S D p) (a : View D E q) :
    View S E (fun x => p (q x)) :=
  ⟨fun j => a.var (h.var j),fun x j => (a.arg x (h.var j)).trans (h.arg (q x) j),
    fun x => (a.size x).trans (h.size _),fun x => (a.high x).trans (h.high _),
    fun x => (a.data x).trans (h.data _)⟩

def View.pre (S : Scope I) (p : J → I) : View S (S.pre p) p :=
  ⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def View.bind (S : Scope I) (v : I → Int) : View S (S.bind v) id :=
  ⟨some,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def Scope.pick (S : Scope I) (k : I → Nat) : Scope (Cursor k) :=
  (S.pre Sigma.fst).bind (fun i => ↑i.2.val)

def View.pick (S : Scope I) (k : I → Nat) : View S (S.pick k) Sigma.fst :=
  ⟨some,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def View.fold (S : Scope I) (k : I → Nat) (d : I → Nat → Int) :
    View S (S.fold k d) Sigma.fst :=
  ⟨fun j => some (some j),fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Poly.view {v : I → Nat} (a : Poly S.n v) (h : View S D p) :
    Poly D.n (fun y => v (p y)) := by
  obtain ⟨d,cap⟩ := a
  exact ⟨d,fun y => by rw [h.size]; exact cap (p y)⟩

theorem Scan.view {v : I → Int} {T : I → Nat} (a : Scan S v T) (h : View S D p) :
    Scan D (fun y => v (p y)) (fun y => T (p y)) := by
  intro P
  obtain ⟨i,hi,run⟩ := a ⟨fun j => P.get (h.var j),P.r,fun _ => P.low _⟩
  refine ⟨i,hi,?_⟩
  intro b hb
  obtain ⟨c,F,small,ev⟩ := run b hb
  refine ⟨c,fun y => F (p y),small.view h,?_⟩
  intro y
  refine ⟨(ev (p y)).1,?_⟩
  intro m hm
  rw [h.high]
  exact (ev (p y)).2 m ⟨fun j => (hm.regs _).trans (h.arg _ j),
    fun j => (hm.heap _).trans (congrFun (h.data y) j)⟩

theorem Read.view {v : I → Int} (a : Read S v) (h : View S D p) :
    Read D (fun y => v (p y)) := (a.scan.view h).read (Poly.const _ _)

theorem Reads.view {v : I → Nat} (a : Reads S v) (h : View S D p) :
    Reads D (fun y => v (p y)) := Read.view (v:=fun x => v x) a h

theorem Reads.index {k : I → Nat} (a : Reads S k) :
    Reads (S.pick k) (fun i => i.2.val) :=
  Read.at_index a (fun x _ => S.data x)

end MSSC.Edition2
