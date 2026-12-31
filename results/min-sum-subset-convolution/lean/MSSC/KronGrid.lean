import MSSC.Kronecker

/-!
Rectangular Kronecker transforms on materialized arrays. A word of
length n+1 is stored in a slice indexed by its last letter. Vectors
share each transformed slice between all output letters. Counts include
one multiplication and one accumulation per input of a local dot product.
They exclude address arithmetic and the counters themselves.
-/
namespace MSSC.Kron
variable {p q n : Nat}

def Grid (p : Nat) : Nat → Type
  | 0 => Int
  | k+1 => Vector (Grid p k) p

def read (p : Nat) : (n : Nat) → Grid p n → Word p n → Int
  | 0,x,_ => x
  | k+1,x,w =>
    let slice : Vector (Grid p k) p := x
    read p k slice[(w (Fin.last k)).val] (fun i => w i.castSucc)

def tally (p : Nat) (f : Fin p → Nat) := (List.ofFn f).sum

theorem tally_const (p : Nat) (f : Fin p → Nat) (c : Nat) (h : ∀ i, f i = c) :
    tally p f = p*c := by
  induction p with
  | zero => simp [tally]
  | succ p ih =>
    have tail := ih (fun i => f i.succ) (fun i => h _)
    unfold tally at *
    rw [List.ofFn_succ,List.sum_cons,h,tail,Nat.succ_mul,Nat.add_comm]

def fill (p : Nat) : (n : Nat) → (Word p n → Int × Nat) → Grid p n × Nat
  | 0,f => f Fin.elim0
  | k+1,f =>
    let ys := Vector.ofFn (fun a : Fin p => fill p k (fun w => f (snoc w a)))
    (ys.map Prod.fst, tally p (fun i => ys[i.val].2))

theorem read_fill (p n : Nat) (f : Word p n → Int × Nat) (w : Word p n) :
    read p n (fill p n f).1 w = (f w).1 := by
  induction n with
  | zero =>
    have e : w = Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [e]
    rfl
  | succ n ih =>
    simp only [read,fill,Vector.getElem_map,Vector.getElem_ofFn,ih]
    rw [snoc_eta]

theorem fill_cost (p n : Nat) (f : Word p n → Int × Nat) (c : Nat) (h : ∀ i, (f i).2 = c) :
    (fill p n f).2 = p^n*c := by
  induction n with
  | zero => simpa [fill] using h Fin.elim0
  | succ n ih =>
    rw [fill]
    dsimp only
    rw [Nat.pow_succ,Nat.mul_comm _ p,Nat.mul_assoc]
    apply tally_const
    intro i
    rw [Vector.getElem_ofFn,ih _ (fun _ => h _)]

def columns (p : Nat) (n : Nat) (f : Word p n → Int) : Grid p n :=
  (fill p n (fun w => (f w,0))).1

theorem read_columns (p n : Nat) (f : Word p n → Int) (w : Word p n) :
    read p n (columns p n f) w = f w :=
  read_fill p n (fun w => (f w,0)) w

def inner (p : Nat) (x y : Fin p → Int) : Int × Nat :=
  let terms := List.ofFn (fun i => x i * y i)
  (terms.sum, 2*terms.length)

theorem inner_value (p : Nat) (x y : Fin p → Int) :
    (inner p x y).1 = sigma p (fun i => x i * y i) := rfl

theorem inner_cost (p : Nat) (x y : Fin p → Int) : (inner p x y).2 = 2*p := by
  simp only [inner,List.length_ofFn]

/-- Recursive implementation. At each height one common vector holds all
transformed input slices. The final gather uses one local dot product
for each output word. -/
def run (M : Matrix p q) : (n : Nat) → Grid p n → Grid q n × Nat
  | 0,x => (x,0)
  | k+1,x =>
    let v : Vector (Grid p k) p := x
    let cache := Vector.ofFn (fun i : Fin p => run M k v[i.val])
    let t := fill q (k+1) (fun y =>
      inner p (fun i => read q k cache[i.val].1 (fun j => y j.castSucc)) (M (y (Fin.last k))))
    (t.1,tally p (fun i => cache[i.val].2) + t.2)

end MSSC.Kron
