import DualColoring.DirectFastSample

/-!
# The parameter-only budget

The rank and the sum of all earlier-neighbor counts bound the number of
dense operations. The recursive arithmetic price is cubic in the field
bit width. The order of the field enters only the initialization budget.
-/

namespace DualColoring.Direct.Fast

def edgeCap (k : Nat) := 2*k*k
def vertexCap (k : Nat) := 2*edgeCap k
def alphabetCap (k : Nat) := 256*(k*edgeCap k)
def levels (k : Nat) := (k+1).log2+1
def bitsCap (k : Nat) := 2*(8+3*levels k)

def coefficient (k : Nat) := kernelRate (alphabetCap k) (bitsCap k) (vertexCap k) k (edgeCap k)
def algebraCap (k : Nat) := coefficient k * 2^k

theorem weight_mono {n n' t t' m m' : Nat} (hn : n ≤ n') (ht : t ≤ t') (hm : m ≤ m') :
    weightBudget n t m ≤ weightBudget n' t' m' := by
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _))
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ hm)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ ht))) _)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _)) _))

theorem pass_mono {b b' n n' t t' m m' : Nat} (hb : b ≤ b') (hn : n ≤ n')
    (ht : t ≤ t') (hm : m ≤ m') : passRate b n t m ≤ passRate b' n' t' m' := by
  have e : productRate b t ≤ productRate b' t' :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  exact Nat.add_le_add e (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul
      (by omega) (by omega))) _))

theorem rate_mono {q q' b b' n n' t t' m m' : Nat} (hq : q ≤ q') (hb : b ≤ b')
    (hn : n ≤ n') (ht : t ≤ t') (hm : m ≤ m') :
    kernelRate q b n t m ≤ kernelRate q' b' n' t' m' := by
  have p := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hb 3)
  have init : initWork b n t m ≤ initWork b' n' t' m' :=
    Nat.add_le_add (Nat.mul_le_mul ht (by omega)) (weight_mono hn ht hm)
  have dense : solveRate b n t m ≤ solveRate b' n' t' m' := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) (pass_mono hb hn ht hm)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by omega) _)) p)
    (Nat.mul_le_mul (Nat.add_le_add_left p _) (Nat.add_le_add init dense))

theorem sample_cap (K : Kernel) {k : Nat} (ht : 0<K.t) (le : K.t ≤ k) (sm : K.N ≤ 2*M K)
    (lo : K.t ≤ M K) (hi : M K ≤ limit K.t) {xs : List Nat} (len : xs.length = K.t) :
    (sample K xs).cost ≤ algebraCap k := by
  have em : M K ≤ edgeCap k := Nat.le_trans (Nat.le_trans hi (threshold_small K.t))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) le)
  have en : K.N ≤ vertexCap k := Nat.le_trans sm (Nat.mul_le_mul_left 2 em)
  have eq : alphabet (degree K) ≤ alphabetCap k := Nat.le_trans
    (alphabet_high (Nat.mul_pos ht (Nat.lt_of_lt_of_le ht lo)))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul le em))
  have eb : (fieldFor (degree K)).bits ≤ bitsCap k := Nat.le_trans (bits_le _)
    (Nat.mul_le_mul_left _ (kernel_width ht le lo hi))
  exact Nat.le_trans (sample_cost K ht sm len) (Nat.mul_le_mul
    (rate_mono eq eb en le em) (Nat.pow_le_pow_right (by decide) le))

end DualColoring.Direct.Fast
