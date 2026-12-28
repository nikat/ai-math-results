import DualColoring.Machine
import DualColoring.Supply

/-!
# Word execution using finite field operation tables

Encode a field element by its position in the complete sampling list.
An instruction reads two register or immediate operands, forms one
row-major address, reads one entry of the selected arithmetic table
and appends that word. The two tables depend only on the supply.

The simulation is nonuniform. Building tables and producing the program
are separate from the execution on an encoded input bank.
-/

namespace DualColoring.RAM.Word
open Binary

def enc (S : Supply) (x : S.carrier) : Nat := S.values.idxOf x

def decode (S : Supply) (i : Nat) : S.carrier := S.values[i]?.getD 0

theorem enc_lt (S : Supply) (x : S.carrier) : enc S x < S.values.length :=
  List.idxOf_lt_length_of_mem (S.complete x)

theorem enc_bits (S : Supply) (x : S.carrier) : enc S x < 2^S.bits :=
  S.order ▸ enc_lt S x

private theorem get_at_index {F : Type} [DecidableEq F] (x : F) (l : List F) (h : x ∈ l) :
    l[l.idxOf x]? = some x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a = x
    · subst a
      simp
    · rw [List.idxOf_cons, show (a == x) = false by simp [e]]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

theorem decode_enc (S : Supply) (x : S.carrier) : decode S (enc S x) = x := by
  rw [decode, enc, get_at_index x _ (S.complete x)]
  rfl

theorem enc_injective (S : Supply) {x y : S.carrier} (h : enc S x = enc S y) : x = y := by
  rw [← decode_enc S x, ← decode_enc S y, h]

private theorem index_at_get {F : Type} [DecidableEq F] (x : F) (l : List F)
    (nd : l.Nodup) (i : Nat) (h : l[i]? = some x) : l.idxOf x = i := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      simp [h]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨ha,hd⟩ := List.nodup_cons.mp nd
      have ne : a ≠ x := by
        intro he
        subst a
        exact ha (List.mem_iff_getElem?.mpr ⟨i,h⟩)
      rw [List.idxOf_cons, show (a == x) = false by simp [ne], ih hd i h]
      rfl

theorem enc_decode (S : Supply) {i : Nat} (h : i < S.values.length) :
    enc S (decode S i) = i := by
  rw [decode, List.getElem?_eq_getElem h, Option.getD_some]
  exact index_at_get _ _ S.distinct i (List.getElem?_eq_getElem h)

structure Tables where
  q : Nat
  add : Array Nat
  mul : Array Nat

def makeTable (S : Supply) (op : S.carrier → S.carrier → S.carrier) : Array Nat :=
  let q := S.values.length
  Array.ofFn fun k : Fin (q^2) =>
    enc S (op (decode S (k.val / q)) (decode S (k.val % q)))

def tables (S : Supply) : Tables :=
  ⟨S.values.length, makeTable S (· + ·), makeTable S (· * ·)⟩

def table (T : Tables) (b : Bool) : Array Nat := if b then T.mul else T.add

theorem table_size (S : Supply) (b : Bool) :
    (table (tables S) b).size = S.values.length^2 := by
  cases b <;> simp [table, tables, makeTable]

theorem tables_size (S : Supply) :
    (tables S).add.size + (tables S).mul.size = 2 * S.values.length^2 := by
  simp [tables, makeTable, Nat.two_mul]

theorem table_lt (S : Supply) (b : Bool) {x : Nat} (hx : x ∈ table (tables S) b) :
    x < S.values.length := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
  cases b <;> simp only [table,tables,makeTable,Bool.false_eq_true,↓reduceIte,
    Array.getElem_ofFn] <;> exact enc_lt _ _

def address (q i j : Nat) : Nat := j + q*i

theorem address_lt {q i j : Nat} (hi : i < q) (hj : j < q) :
    address q i j < q^2 := by
  have h : q*(i+1) ≤ q*q := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at h
  rw [address, Nat.pow_two]
  omega

theorem table_access (S : Supply) (b : Bool) {i j : Nat}
    (hi : i < S.values.length) (hj : j < S.values.length) :
    address (tables S).q i j < (table (tables S) b).size := by
  rw [table_size]
  exact address_lt hi hj

def lookup (T : Tables) (b : Bool) (i j : Nat) : Nat :=
  (table T b)[address T.q i j]?.getD 0

private theorem lookup_op (S : Supply) (op : S.carrier → S.carrier → S.carrier)
    (x y : S.carrier) :
    (makeTable S op)[address S.values.length (enc S x) (enc S y)]?.getD 0 =
      enc S (op x y) := by
  have hy := enc_lt S y
  have pos : 0 < S.values.length := Nat.zero_lt_of_lt hy
  rw [makeTable]
  simp only [Array.getElem?_ofFn, dif_pos (address_lt (enc_lt S x) hy), Option.getD_some]
  rw [address, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hy, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy, decode_enc, decode_enc]

theorem lookup_enc (S : Supply) (b : Bool) (x y : S.carrier) :
    lookup (tables S) b (enc S x) (enc S y) =
      enc S (if b then x * y else x + y) := by
  cases b
  · exact lookup_op S (· + ·) x y
  · exact lookup_op S (· * ·) x y

def arg (S : Supply) : Arg S.carrier → Arg Nat
  | .lit x => .lit (enc S x)
  | .reg i => .reg i

def instr (S : Supply) (i : Instr S.carrier) : Instr Nat :=
  ⟨arg S i.a, arg S i.b, i.mul⟩

def emit (T : Tables) (buf : Array Nat) (i : Instr Nat) : Array Nat :=
  buf.push (lookup T i.mul (i.a.load buf) (i.b.load buf))

def execute (T : Tables) (buf : Array Nat) (p : List (Instr Nat)) : Array Nat :=
  p.foldl (emit T) buf

theorem execute_size (T : Tables) (buf : Array Nat) (p : List (Instr Nat)) :
    (execute T buf p).size = buf.size + p.length := by
  induction p generalizing buf with
  | nil => rfl
  | cons i p ih =>
    change (execute T (emit T buf i) p).size = _
    rw [ih, List.length_cons, emit, Array.size_push]
    omega

theorem valid (S : Supply) {n : Nat} {a : Arg S.carrier} (h : a.valid n) :
    (arg S a).valid n := by
  cases a <;> exact h

theorem safe (S : Supply) {n : Nat} {p : List (Instr S.carrier)} (h : Safe n p) :
    Safe n (p.map (instr S)) := by
  induction p generalizing n with
  | nil => exact True.intro
  | cons i p ih =>
    rw [Safe] at h
    exact ⟨valid S h.1, valid S h.2.1, ih h.2.2⟩

theorem arg_load (S : Supply) (buf : Array S.carrier) (a : Arg S.carrier)
    (h : a.valid buf.size) :
    (arg S a).load (buf.map (enc S)) = enc S (a.load buf) := by
  cases a with
  | lit x => rfl
  | reg i =>
    change i < buf.size at h
    simp only [arg, Arg.load, Array.size_map, Array.getElem?_map,
      Array.getElem?_eq_getElem (show buf.size-1-i < buf.size by omega)]
    rfl

theorem emit_eq (S : Supply) (buf : Array S.carrier) (i : Instr S.carrier)
    (ha : i.a.valid buf.size) (hb : i.b.valid buf.size) :
    emit (tables S) (buf.map (enc S)) (instr S i) = (write buf i).map (enc S) := by
  simp only [emit, instr, arg_load S _ _ ha, arg_load S _ _ hb, lookup_enc,
    write, Array.map_push]

theorem execute_eq (S : Supply) (buf : Array S.carrier) (p : List (Instr S.carrier))
    (h : Safe buf.size p) :
    execute (tables S) (buf.map (enc S)) (p.map (instr S)) =
      (runArray buf p).map (enc S) := by
  induction p generalizing buf with
  | nil => rfl
  | cons i p ih =>
    rw [Safe] at h
    change execute (tables S) (emit (tables S) (buf.map (enc S)) (instr S i))
      (p.map (instr S)) = (runArray (write buf i) p).map (enc S)
    rw [emit_eq S _ _ h.1 h.2.1]
    exact ih _ (by rw [write, Array.size_push]; exact h.2.2)

theorem simulate (S : Supply) (buf : Array S.carrier) (p : List (Instr S.carrier))
    (out : Arg S.carrier) (safe : Safe buf.size p) (ok : out.valid (buf.size+p.length)) :
    (arg S out).load (execute (tables S) (buf.map (enc S)) (p.map (instr S))) =
      enc S (out.load (runArray buf p)) := by
  have hlen := congrArg Array.size (execute_eq S buf p safe)
  simp only [execute_size, Array.size_map, List.length_map] at hlen
  rw [execute_eq S _ _ safe]
  exact arg_load S _ _ (by rwa [← hlen])

/-- Index words and literals have distinct bounds. -/
def Fits (q n : Nat) : Arg Nat → Prop
  | .lit x => x < q
  | .reg i => i < n

theorem arg_fits (S : Supply) {n : Nat} {a : Arg S.carrier} (h : a.valid n) :
    Fits S.values.length n (arg S a) := by
  cases a with
  | reg i => exact h
  | lit x => exact enc_lt S x

def Bounded (q : Nat) (buf : Array Nat) : Prop := ∀ x ∈ buf, x < q

theorem bounded (S : Supply) (buf : Array S.carrier) : Bounded S.values.length (buf.map (enc S)) := by
  intro n hn
  obtain ⟨x,_,rfl⟩ := Array.mem_map.mp hn
  exact enc_lt _ _

theorem load_lt {q : Nat} {buf : Array Nat} {a : Arg Nat}
    (h : Bounded q buf) (ok : Fits q buf.size a) : a.load buf < q := by
  cases a with
  | lit _ => exact ok
  | reg i =>
    change i < buf.size at ok
    have lt : buf.size-1-i < buf.size := by omega
    rw [Arg.load, Array.getElem?_eq_getElem lt, Option.getD_some]
    exact h _ (Array.getElem_mem lt)

/-- This predicate checks the runtime operands, the selected table address,
and all intermediate data words at every instruction, including the final
register bank. In particular no default branch of a table read is used. -/
def Checked (T : Tables) : Array Nat → List (Instr Nat) → Prop
  | buf, [] => Bounded T.q buf
  | buf, i :: p =>
    Bounded T.q buf ∧ Fits T.q buf.size i.a ∧ Fits T.q buf.size i.b ∧
    address T.q (i.a.load buf) (i.b.load buf) < (table T i.mul).size ∧
    Checked T (emit T buf i) p

theorem checked (S : Supply) (buf : Array S.carrier) (p : List (Instr S.carrier))
    (h : Safe buf.size p) :
    Checked (tables S) (buf.map (enc S)) (p.map (instr S)) := by
  induction p generalizing buf with
  | nil => exact bounded S buf
  | cons i p ih =>
    rw [Safe] at h
    rw [List.map_cons, Checked]
    have ha : Fits S.values.length (buf.map (enc S)).size (arg S i.a) :=
      arg_fits S (by rw [Array.size_map]; exact h.1)
    have hb : Fits S.values.length (buf.map (enc S)).size (arg S i.b) :=
      arg_fits S (by rw [Array.size_map]; exact h.2.1)
    have b := bounded S buf
    refine ⟨b,ha,hb,table_access S _ (load_lt b ha) (load_lt b hb),?_⟩
    rw [emit_eq S _ _ h.1 h.2.1]
    exact ih _ (by rw [write, Array.size_push]; exact h.2.2)

theorem checked_output (S : Supply) (buf : Array S.carrier) (p : List (Instr S.carrier))
    (out : Arg S.carrier) (h : Safe buf.size p) (ok : out.valid (buf.size+p.length)) :
    let result := execute (tables S) (buf.map (enc S)) (p.map (instr S))
    Fits S.values.length result.size (arg S out) ∧
      (arg S out).load result < S.values.length := by
  refine ⟨arg_fits S ?_, ?_⟩
  · simpa only [execute_size, Array.size_map, List.length_map] using ok
  · rw [simulate S buf p out h ok]
    exact enc_lt S _

/-- One operand-mode test. A register operand additionally takes two
subtractions and one data read. Literal payloads are in the instruction. -/
def fetch (buf : Array Nat) (a : Arg Nat) : Nat × Nat :=
  (a.load buf, match a with | .reg _ => 4 | .lit _ => 1)

/-- Charge five words of instruction fetch, both operands, the table
selector, address multiplication and addition plus table read, one data
write and the next-free increment, and one program step. -/
def issue (T : Tables) (buf : Array Nat) (i : Instr Nat) : Array Nat × Nat :=
  let x := fetch buf i.a
  let y := fetch buf i.b
  (buf.push (lookup T i.mul x.1 y.1), 5 + x.2 + y.2 + 1 + 3 + 2 + 1)

/-- The cost here is for running a supplied program with resident tables. -/
def metered (T : Tables) (buf : Array Nat) : List (Instr Nat) → Array Nat × Nat
  | [] => (buf,0)
  | i :: p =>
    let first := issue T buf i
    let rest := metered T first.1 p
    (rest.1, first.2 + rest.2)

theorem metered_eq (T : Tables) (buf : Array Nat) (p : List (Instr Nat)) :
    (metered T buf p).1 = execute T buf p := by
  induction p generalizing buf with
  | nil => rfl
  | cons i p ih => exact ih (emit T buf i)

theorem metered_bound (T : Tables) (buf : Array Nat) (p : List (Instr Nat)) :
    (metered T buf p).2 ≤ 20 * p.length := by
  induction p generalizing buf with
  | nil => simp [metered]
  | cons i p ih =>
    have step : (issue T buf i).2 ≤ 20 := by
      have cost (a : Arg Nat) : (fetch buf a).2 ≤ 4 := by
        cases a <;> simp [fetch]
      have ha := cost i.a
      have hb := cost i.b
      simp only [issue]
      omega
    rw [metered, List.length_cons, Nat.mul_succ, Nat.add_comm (20*p.length)]
    exact Nat.add_le_add step (ih _)

end DualColoring.RAM.Word
