import SerialTag32.EcoSort

/-! A clean pair of tracks is determined by its length, ordered
payload and number of marks. This recovers the original physical codec. -/
namespace SerialTag32.Eco
open Source Sorting Stacks

def paint (k : Nat) : List Code → Rows
  | [] => []
  | a::as => (a,decide (as.length < k)) :: paint k as

def wrap (x : Option Token) : Code := x.map some
def book (xs : Slots) := xs.map wrap ++ [sep]
def rows (C : Nat) (xs : Slots) := paint (C/4-1) (book xs)

theorem layout (C : Nat) (xs : Slots) : stream (rows C xs) = Codec.layout C xs := by
  induction xs with
  | nil =>
    have a : (0 < C/4-1) = (1 < C/4) := propext (by omega)
    simp [stream,rows,paint,book,sep,byte,stop,Codec.layout,a]
  | cons x xs ih =>
    have a : (xs.length+1 < C/4-1) = (xs.length+2 < C/4) := propext (by omega)
    have b (f : Bool) : byte (wrap x,f) = Codec.slot f x := by rcases x with _ | ⟨s,b⟩ <;> rfl
    rw [Codec.layout,← ih]
    simp [stream,rows,book,paint,a,b]

theorem paint_codes (k : Nat) (as : List Code) : codes (paint k as) = as := by
  induction as <;> simp [paint,codes] at * <;> assumption

theorem paint_marks (k : Nat) (as : List Code) :
    marks (paint k as) = List.replicate (as.length-k) none ++
      List.replicate (min k as.length) (some ()) := by
  induction as with
  | nil => simp [paint,marks]
  | cons a as ih =>
    change mark (a,decide (as.length < k)) :: marks (paint k as) = _
    rw [ih,List.length_cons]
    by_cases e : as.length < k
    · simp [mark,e,show as.length-k=0 by omega,show as.length+1-k=0 by omega,
        Nat.min_eq_right (Nat.le_of_lt e),Nat.min_eq_right e,List.replicate_succ]
    · simp [mark,e,show as.length+1-k=as.length-k+1 by omega,
        Nat.min_eq_left (Nat.le_of_not_gt e),Nat.min_eq_left (show k≤as.length+1 by omega),
        List.replicate_succ]

theorem project {x y : Rows} (c : codes x = codes y) (d : marks x = marks y) : x = y := by
  induction x generalizing y with
  | nil => simpa [codes] using c.symm
  | cons a x ih =>
    cases y with
    | nil => simp [codes] at c
    | cons b y =>
      obtain ⟨u,r⟩ := List.cons.inj c
      obtain ⟨v,s⟩ := List.cons.inj d
      rw [ih r s]
      have eq : a = b := by
        obtain ⟨a,f⟩ := a;obtain ⟨b,g⟩ := b
        cases f <;> cases g <;> simp [mark] at v <;> exact Prod.ext u rfl
      rw [eq]

theorem units (l : List Unit) : l.map some = List.replicate l.length (some ()) := by
  induction l <;> simp [List.replicate_succ, *]

theorem canonical (xs : Rows) (e : fuel xs = 0) :
    xs = paint (weight xs) (List.replicate (xs.length-(load xs).length) none ++ (load xs).map some) := by
  obtain ⟨ec,em⟩ := Nat.max_eq_zero_iff.mp e
  have a := count (codes xs)
  have b := count (marks xs)
  rw [show (codes xs).length = xs.length by simp [codes]] at a
  rw [show (marks xs).length = xs.length by simp [marks]] at b
  have u : (load xs).length ≤ xs.length := by unfold load;omega
  have v : weight xs ≤ xs.length := by unfold weight;omega
  apply project
  · rw [paint_codes]
    rw [load,show xs.length-(contents (codes xs)).length = holes (codes xs) by omega]
    exact sorted _ ec
  · rw [paint_marks,List.length_append,List.length_map,List.length_replicate,Nat.sub_add_cancel u,
      Nat.min_eq_left v]
    have z := sorted (marks xs) em
    rw [normal,units,show holes (marks xs) = xs.length-weight xs by unfold weight;omega] at z
    exact z

def live (xs : Slots) := (contents xs).map some ++ [none]

theorem placed_rows {xs : Rows} {C : Nat} {ys : Slots} (e : fuel xs = 0)
    (a : xs.length+1 = C) (b : load xs = live ys) (c : weight xs = C/4-1) :
    xs = rows C (place C ys) := by
  apply (canonical xs e).trans
  rw [c,b,live,List.length_append,List.length_map,List.length_singleton,
    show xs.length - ((contents ys).length+1) = C-((contents ys).length+2) by omega]
  simp [rows,book,place,List.map_replicate,Function.comp_def,wrap,sep]

theorem again {ι : Type} {f : Frame ι} (h : well f) : place f.cap f.slots = f.slots := by
  have a := count f.slots
  have b := h.2.1
  unfold place
  rw [show f.cap - ((contents f.slots).length+2) = holes f.slots by omega]
  exact (sorted _ h.2.2).symm

end SerialTag32.Eco
