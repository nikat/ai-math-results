import ClockSpectra.PeriodFast
import ClockSpectra.PeriodTable
import ClockSpectra.SingletonGcd

/-! From physical production products to walks. The two lanes keep
independent carries. Their signed lengths share one coordinate. -/
namespace ClockSpectra.PeriodTable
open Profile Linear Same
variable {P : Rules} {d : Nat}
abbrev Coord (d : Nat) := Option (Bool × Block d)
abbrev Routing (d : Nat) := Block d → Block d
def basis (d : Nat) : Index (Block d) := ⟨blocks d,mem_blocks⟩
def coords (d : Nat) : Index (Coord d) where
  all := none :: (blocks d).flatMap fun x => [some (false,x),some (true,x)]
  covers := by
    rintro (_|⟨b,x⟩)
    · simp
    · apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨x,mem_blocks x,?_⟩
      cases b <;> simp

instance stateDec (d : Nat) : DecidableEq (Routing d) := eqDec (basis d)
def lane (b : Bool) (n : Int) (f : Block d → Int) : V (Coord d)
  | none => n
  | some (c,x) => if c = b then f x else 0

namespace ShiftChart
variable (C : ShiftChart P) (b : Bool) (n : Int)

def machine : Machine (Fin 3) (Routing C.d) (Coord C.d) where
  letters := ⟨[0,1,2],by decide⟩
  states := fun _ => maps (basis C.d)
  next q i x := C.out i (q x)
  weight q i := lane b n fun x => C.offset i (q x)

def send (q : Routing C.d) : List (Fin 3) → Routing C.d
  | [] => q
  | i::w => send (fun x => C.out i (q x)) w

def offsetSum (q : Routing C.d) : List (Fin 3) → Block C.d → Int
  | [] => fun _ => 0
  | i::w => fun x => C.offset i (q x) + offsetSum (fun y => C.out i (q y)) w x

theorem run_eq (q : Routing C.d) (w) : (C.machine b n).run q w = C.send q w := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih => rw [Machine.run,send];exact ih _

theorem total_eq (q : Routing C.d) (w) :
    (C.machine b n).total q w = lane b (w.length*n) (C.offsetSum q w) := by
  induction w generalizing q with
  | nil =>
    funext j;rcases j with _|⟨c,x⟩ <;> simp [Machine.total,nilV,lane,offsetSum]
  | cons i w ih =>
    rw [Machine.total,ih]
    funext j
    rcases j with _|⟨c,x⟩
    · simp [plus,machine,lane,Int.add_mul,Int.add_comm]
    · by_cases e : c=b <;> simp [plus,machine,lane,offsetSum,e]

theorem physical (q : Routing C.d) (w : List (Fin 3)) (x : Block C.d) (p : Mask) :
    op P true (w.flatMap P) (put (q x) p) =
      put (C.send q w x) (C.Tq (C.offsetSum q w x) p) := by
  induction w generalizing q p with
  | nil => simp [send,offsetSum,C.Tq_zero]
  | cons i w ih =>
    rw [List.flatMap_cons,op_append,Same.prod,C.spec,send,offsetSum]
    rw [ih (fun y => C.out i (q y)),←C.Tq_add]
    rfl

def sums (q : Routing C.d) := (C.machine b n).fastImage id q

theorem sums_iff {q : Routing C.d} {v : V (Coord C.d)} :
    Hit (C.sums b n q) v ↔ ∃ w, C.send id w = q ∧
      lane b (w.length*n) (C.offsetSum id w) = v := by
  simp only [sums,Machine.fastImage_iff,run_eq,total_eq]

theorem bounded (hb : ∀ i, Bounded P (P i)) (w : List (Fin 3)) :
    Bounded P (w.flatMap P) := by
  induction w with
  | nil => exact (realizes_nil _).1
  | cons i w ih =>
    rw [List.flatMap_cons]
    exact bounded_append.mpr ⟨hb i,ih⟩

theorem physical_iff (hb : ∀ i, Bounded P (P i)) {q : Routing C.d} {m : Mask}
    (hq : ∀ x p, add (put x p) m = put (q x) p) (w : List (Fin 3)) :
    Realizes P (w.flatMap P) m ↔ C.send id w = q ∧ ∀ x, C.offsetSum id w x = 0 := by
  constructor
  · intro h
    have aux (x : Block C.d) (p : Mask) := put_eq
      (((C.physical id w x p).symm.trans (op_realizes true h (put x p))).trans (hq x p))
    exact ⟨funext fun x => (aux x zero).1,fun x => C.Tq_faithful (funext fun p => (aux x p).2)⟩
  · rintro ⟨he,hz⟩
    have ht : XorMode (op P true (w.flatMap P)) m := by
      intro p
      obtain ⟨x,t,rfl⟩ := put_surj C.d p
      rw [hq]
      simpa [he,hz,C.Tq_zero] using C.physical id w x t
    refine stream_iff.mpr ⟨?_,?_⟩
    · obtain ⟨N,hN⟩ := bounded hb w
      exact ⟨N,fun _ _ => hN _⟩
    intro p
    have h := ht (norm true p)
    simp only [op,norm_norm] at h
    funext j
    simpa [norm,add] using congrFun h j

end ShiftChart
end ClockSpectra.PeriodTable
