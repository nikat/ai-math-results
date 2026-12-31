import DualColoring.DirectCoding
import DualColoring.UniformMatrix

/-!
# Fast implementation of the table primitive

Pack and unpack bridge the square-zero tower and the ranked array routine.
The arithmetic engine is the recursive quadratic tower. An invocation of
the ranked program uses precisely its original work record. The outer
meter allows one common conservative price for a dense table pass.
-/

namespace DualColoring.Direct.Fast
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Binary Square Projection Convolution
open Uniform (Work Vec Ops Rep tick walk)

def arithmetic (d : Nat) :=
  Uniform.Layer.descend (alphabet d) (alphabet d) Uniform.Layer.base

theorem arithmetic_eq (d : Nat) :
    (arithmetic d).view.tab = Uniform.ops (fieldFor d) := by
  have e := (Uniform.Layer.descend_models (alphabet d) (alphabet d)
    Uniform.Layer.base_models).view_eq
  rw [Uniform.seed_eq,Uniform.climb_eq,Uniform.direct_rep] at e
  unfold fieldFor arithmetic
  rw [e]
  rfl

theorem arithmetic_price {d : Nat} (pos : 0 < d) :
    (arithmetic d).setup + (arithmetic d).price ≤ 512 * alphabet d := by
  have := large d
  exact Uniform.Layer.start_bound _ _ (by omega) (by omega)

theorem arithmetic_call (d : Nat) (b : Bool) (i j : Nat) :
    ((arithmetic d).call b i j).2 ≤ (arithmetic d).price :=
  Uniform.Layer.descend_priced _ _ _ Uniform.Layer.base_priced _ _ _

theorem arithmetic_bits (d : Nat) :
    (arithmetic d).setup + (arithmetic d).price + 16 ≤ 64*(fieldFor d).bits^3 := by
  unfold arithmetic fieldFor
  exact Uniform.Layer.descend_bits _ _ (L := Uniform.Layer.base) (S := start) rfl (by decide)

variable (S : Supply) [C : Coding S] (t : Nat)

abbrev A := Algebra S.param.ct t

/-- The traversal charge covers flattening or rebuilding the tower,
the mask order and the conversion between lists and arrays. -/
def traversal (t : Nat) := 64*(t+1)^2*2^t
def conversion (b t : Nat) := (32*b+4+64*(t+1)^2)*2^t

def pack (x : A S t) : Work Vec :=
  let a := walk (encode S.param.ct t x) C.put
  ⟨a.val.toArray,a.cost + traversal t⟩

theorem pack_rep (x : A S t) : Rep S t (pack S t x).val x := by
  intro s hs
  simp only [Uniform.read,pack,Uniform.walk_val,C.encode,encode_coeff,
    List.getElem?_toArray,List.getElem?_map,Uniform.at_index hs,Option.map_some,Option.getD_some]

theorem pack_cost (x : A S t) : (pack S t x).cost ≤ conversion S.bits t := by
  have e := Uniform.walk_bound (encode S.param.ct t x) C.put
    (c := 32*S.bits) (fun z _ => Nat.le_trans (Nat.le_add_right _ 16) (C.put_cost z))
  rw [encode_length,Nat.mul_comm] at e
  unfold pack conversion
  rw [Nat.add_mul]
  exact Nat.add_le_add_right e _

def unpack (X : Vec) : Work (A S t) :=
  let a := walk (masks (layout t)) (fun s => C.get (Uniform.read X s))
  ⟨decode S.param.ct t a.val,a.cost + traversal t⟩

theorem unpack_rep {x : A S t} {X : Vec} (h : Rep S t X x) : (unpack S t X).val = x := by
  have e : ((masks (layout t)).map fun s => RAM.Word.decode S (Uniform.read X s)) =
      encode S.param.ct t x := by
    rw [encode_coeff]
    exact List.map_congr_left fun s hs => by rw [h s hs,RAM.Word.decode_enc]
  simp only [unpack,Uniform.walk_val,C.decode,e,decode_encode]

theorem unpack_cost (X : Vec) : (unpack S t X).cost ≤ conversion S.bits t := by
  have e := Uniform.walk_bound (masks (layout t)) (fun s => C.get (Uniform.read X s))
    (c := 32*S.bits) (fun _ _ => Nat.le_trans (Nat.le_add_right _ 16) (C.get_cost _))
  rw [Uniform.size_masks,Nat.mul_comm] at e
  unfold unpack conversion
  rw [Nat.add_mul]
  exact Nat.add_le_add_right e _

def product (T : Ops) (x y : A S t) : Work (A S t) := do
  let a ← pack S t x
  let b ← pack S t y
  let z ← C.put 0
  let u ← Uniform.product T z t a b
  unpack S t u

theorem product_val {T : Ops} (ht : T = Uniform.ops S) (x y : A S t) :
    (product S t T x y).val = x*y := by
  subst T
  simp only [product,Uniform.bind_val,C.encode]
  exact unpack_rep S t (Uniform.product_rep (pack_rep S t x) (pack_rep S t y))

def productRate (b t : Nat) := 1080*(t+1)^4+4*(32*b+4+64*(t+1)^2)

theorem product_cost (T : Ops) (x y : A S t) :
    (product S t T x y).cost ≤ productRate S.bits t*2^t := by
  have z : (C.put 0).cost ≤ conversion S.bits t := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    have := C.put_cost 0
    omega
  simp only [product,Uniform.bind_cost]
  refine Nat.le_trans (Nat.add_le_add (pack_cost S t x) (Nat.add_le_add (pack_cost S t y)
    (Nat.add_le_add z (Nat.add_le_add (Uniform.product_cost_sharp _ _ _ _ _) (unpack_cost S t _))))) ?_
  rw [productRate,Nat.add_mul,Nat.mul_assoc 4]
  unfold conversion
  omega

/-- A matrix lookup is used for every pair in range. The fallback makes
the total functions agree even on irrelevant out-of-range arguments. -/
def readMatrix (G : Graph) (n : Nat) (m : Array Bool) (i j : Nat) : Bool :=
  if i<n ∧ j<n then m[i*n+j]?.getD false else G.adj i j

theorem readMatrix_eq (G : Graph) (n : Nat) : readMatrix G n (Uniform.matrix n G) = G.adj := by
  funext i j
  rw [readMatrix]
  split
  next h => rw [Uniform.matrix_read G h.1 h.2]; rfl
  rfl

theorem graph_ext {G H : Graph} (e : G.adj = H.adj) : G = H := by
  cases G; cases H; cases e; rfl

theorem kernel_ext {K L : Kernel} (g : K.G=L.G) (n : K.N=L.N) (t : K.t=L.t) : K=L := by
  cases K; cases L; cases g; cases n; cases t; rfl

def materialize (K : Kernel) : Kernel :=
  let G : Graph := {
    adj := readMatrix K.G K.N (Uniform.matrix K.N K.G)
    symm := by rw [readMatrix_eq]; exact K.G.symm
    loopless := by rw [readMatrix_eq]; exact K.G.loopless }
  have e : G = K.G := graph_ext (readMatrix_eq _ _)
  ⟨G,K.N,K.t,K.rank,by rw [e]; exact K.degree⟩

theorem materialize_eq (K : Kernel) : materialize K = K := by
  exact kernel_ext (graph_ext (readMatrix_eq K.G K.N)) rfl rfl

end DualColoring.Direct.Fast
