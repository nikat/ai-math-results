import SerialTag32.InputLength

/-! A numbered two-stack program with many independently programmable
outputs. The prefix of a tree address is saved on the right stack in
reverse order. Unreachable labels can be redirected to row zero. -/
namespace SerialTag32
namespace Lower
open Source

inductive Label where
  | setup (i : Nat)
  | root (saved : Bits)
  | save (saved : Bits) (b : Bool)
  | writer (w : Bits)
  | inc (i : Nat) (c : Bool)
  | put (i : Nat) (c b : Bool)
  | clean (i : Nat)
  deriving DecidableEq,Repr

def tree : Nat → List Bits
  | 0 => [[]]
  | k+1 => Paired.words (k+1) ++ tree k

theorem words_len (i : Nat) : (Paired.words i).length = 2^i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Paired.words,ih,Nat.pow_succ];omega

theorem tree_len (k : Nat) : (tree k).length+1 = 2*2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tree,List.length_append,words_len,Nat.pow_succ];omega

theorem tree_mem {xs : Bits} {k : Nat} (h : xs.length ≤ k) : xs ∈ tree k := by
  induction k with
  | zero => simp [tree,List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]
  | succ k ih =>
    rw [tree,List.mem_append,Paired.enumerated]
    by_cases e : xs.length = k+1
    · exact .inl e
    · exact .inr (ih (by omega))

def rows (k : Nat) : List Label :=
  (List.range (k+1)).map Label.setup ++
  (List.range (k+1)).map Label.clean ++
  (List.range (k+1)).map (fun i => .inc i true) ++
  (List.range (k+1)).map (fun i => .inc i false) ++
  (List.range (k+1)).map (fun i => .put i true true) ++
  (List.range (k+1)).map (fun i => .put i true false) ++
  (List.range (k+1)).map (fun i => .put i false true) ++
  (List.range (k+1)).map (fun i => .put i false false) ++
  (tree k).map Label.root ++
  (tree k).map (fun w => .save w true) ++
  (tree k).map (fun w => .save w false) ++
  (tree k).map Label.writer

theorem rows_bound (k : Nat) : (rows k).length + 1 ≤ 20*2^k := by
  simp only [rows,List.length_append,List.length_map,List.length_range]
  have := tree_len k
  have := Nat.lt_two_pow_self (n := k)
  omega

def labels (k : Nat) := Label.setup k :: rows k

def index (k : Nat) (l : Label) : Fin ((rows k).length+1) :=
  if h : (labels k).idxOf l < (labels k).length then ⟨_,h⟩ else 0

theorem found {k : Nat} {l : Label} (h : l ∈ rows k) : (labels k).get (index k l) = l := by
  have a := List.idxOf_lt_length_of_mem (List.mem_cons_of_mem (Label.setup k) h)
  have b : (labels k).idxOf l < (labels k).length := a
  rw [index,dite_eq_left b]
  exact List.getElem_idxOf b

theorem start_index (k : Nat) : index k (.setup k) = 0 := by
  simp [index,labels]

def instruction (k : Nat) (f : Bits → Bits) : Label → Instr (Fin ((rows k).length+1))
  | .setup 0 => .jump (index k (.root []))
  | .setup (i+1) => .push false false (index k (.setup i))
  | .root xs =>
    if xs.length = k then .jump (index k (.writer (f xs).reverse))
    else .pop false 0 (index k (.save xs false)) (index k (.save xs true))
  | .save xs b => .push true b (index k (.root (b::xs)))
  | .writer [] => .jump (index k (.inc k true))
  | .writer (b::w) => .push false b (index k (.writer w))
  | .inc 0 true => .jump (index k (.clean k))
  | .inc 0 false => .jump (index k (.root []))
  | .inc (i+1) c => .pop true 0 (index k (.put i c false)) (index k (.put i c true))
  | .put i c b => .push false (b ^^ c) (index k (.inc i (b && c)))
  | .clean 0 => .halt
  | .clean (i+1) => .pop false 0 (index k (.clean i)) 0

def printer (k : Nat) (f : Bits → Bits) : Program ((rows k).length+1) :=
  fun i => instruction k f ((labels k).get i)

def Run (k : Nat) (f : Bits → Bits) (l : Label) (a b out : Bits) :=
  Halts (printer k f) ⟨index k l,a,b⟩ out []

variable {k : Nat} {f : Bits → Bits} {out : Bits}

theorem go {l l' : Label} {a b a' b' : Bits} (h : l ∈ rows k)
    (e : eval (instruction k f l) ⟨index k l,a,b⟩ = some ⟨index k l',a',b'⟩)
    (tail : Run k f l' a' b' out) : Run k f l a b out :=
  .more (by simp only [Source.step,printer,found h,e]) tail

theorem contains_setup (i : Nat) (hi : i ≤ k) : Label.setup i ∈ rows k := by
  simp [rows,Nat.lt_succ_of_le hi]

theorem contains_clean (i : Nat) (hi : i ≤ k) : Label.clean i ∈ rows k := by
  simp [rows,Nat.lt_succ_of_le hi]

theorem contains_root (s : Bits) (hi : s.length ≤ k) : Label.root s ∈ rows k := by
  simp [rows,tree_mem hi]

theorem contains_save (s : Bits) (b : Bool) (hi : s.length ≤ k) : Label.save s b ∈ rows k := by
  cases b <;> simp [rows,tree_mem hi]

theorem contains_write (s : Bits) (hi : s.length ≤ k) : Label.writer s ∈ rows k := by
  simp [rows,tree_mem hi]

theorem contains_inc (i : Nat) (b : Bool) (hi : i ≤ k) : Label.inc i b ∈ rows k := by
  cases b <;> simp [rows,Nat.lt_succ_of_le hi]

theorem contains_put (i : Nat) (b c : Bool) (hi : i ≤ k) : Label.put i b c ∈ rows k := by
  cases b <;> cases c <;> simp [rows,Nat.lt_succ_of_le hi]

end Lower
end SerialTag32
