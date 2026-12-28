import DualColoring.UniformSetup
import DualColoring.UniformScan
import DualColoring.UniformMatrix
import DualColoring.UniformPeel

/-!
# A uniform word-array algorithm for Dual Coloring

The executable entry point takes two dimensions, the row-major adjacency
matrix and a random tape. It constructs its own field arithmetic, computes
the residual size, and runs just the corresponding search. There is no
program argument. The field tower, search family and correctness proofs
are specifications used to verify these numeric loops.
-/
attribute [local irreducible] DualColoring.Binary.sampleField

namespace DualColoring.Uniform
open Binary RAM RAM.Word Sieve

theorem surviving (G : Graph) (n k : Nat) (hk : k ≤ n) :
    let W := (reduce G n k).val
    W.length ≤ n ∧ W.length - (n-k) ≤ k ∧
    ∀ v < W.length, (G.relabel W).complement.degree (List.range W.length) v <
      W.length - (n-k) := by
  have hv : k ≤ (List.range n).length := by simpa only [List.length_range] using hk
  have h := (G.peel_specification List.nodup_range hv).2.2
  rw [List.length_range] at h
  rw [reduce_eq]
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- The final polynomial charge covers input setup, the random tape, the
survivor count, the initial empty bank and the zero test. -/
def runGraph (n k : Nat) (hk : k ≤ n) (G : Graph) (xs : Vec) : Work Bool :=
  let K := SetupMachine.program.run n
  let W := reduce G n k
  let r := residualRun (direct K.1) (G.relabel W.val) (Nat.sub_le W.val.length (n-k))
    (surviving G n k hk).2.2 xs
  ⟨decide (r.val ≠ K.1.zero), K.2 + (W.cost + (256*(n+1)^2 + r.cost))⟩

/-- One fixed algorithm. The main theorem assumes k ≤ n. -/
def solve (n k : Nat) (a : Array Bool) (xs : Vec) : Work Bool :=
  if hk : k ≤ n then runGraph n k hk (graph n a) xs else tick 4 false

def answer (n k : Nat) (G : Graph) (xs : List Nat) :=
  (solve n k (matrix n G) xs.toArray).val

theorem charged (G : Graph) {n k : Nat} (hk : k ≤ n) (xs : Vec) :
    let N := (reduce G n k).val.length
    (runGraph n k hk G xs).cost ≤ costRate n (generate n).1.tab.q N (N-(n-k)) := by
  simp only [runGraph,(SetupMachine.run_eq n).1]
  exact Nat.add_le_add (SetupMachine.setup n).2 (Nat.add_le_add (reduce_cost G n k)
    (Nat.add_le_add_left (residual_cost _ _ _ _ _) _))

theorem score_eq (S : Supply) {n k : Nat} (hk : k ≤ n) (G : Graph)
    (large : n ≤ S.values.length) (xs : List Nat) :
    let W := (reduce G n k).val
    let D := spec S (G.relabel W) (Nat.sub_le W.length (n-k))
      (surviving G n k hk).2.2 (Nat.le_trans (surviving G n k hk).1 large) xs
    D.output () = score S.param.ct S.values S.distinct (List.range n) k
      (G,xs.map (unpack S)) := by
  let V := List.range n
  let r := V.length-k
  have aux (W : List Nat) (m : Nat)
      (deg : ∀ v < W.length, (G.relabel W).complement.degree (List.range W.length) v <
        W.length - m) (big : W.length ≤ S.values.length)
      (hw : W = G.peel V r) (hm : m = r) :
      (spec S (G.relabel W) (Nat.sub_le W.length m) deg big xs).output () =
        score S.param.ct S.values S.distinct V k (G,xs.map (unpack S)) := by
    subst W m
    unfold score scoreAt order
    dsimp only
    split
    · rfl
    · rename_i bad
      exact False.elim (bad ⟨deg,big⟩)
  exact aux _ _ _ _ (by simp only [V,r,List.length_range,reduce_eq])
    (by simp only [r,V,List.length_range])

theorem run_eq (S : Supply) {n k : Nat} (hk : k ≤ n)
    (field : (generate n).1 = represent S) (large : n ≤ S.values.length)
    (G : Graph) (xs : List Nat) :
    (runGraph n k hk G xs.toArray).val =
      zeroTest S.param.ct S.values S.distinct (List.range n) k G (xs.map (unpack S)) := by
  have le := Nat.le_trans (surviving G n k hk).1 large
  have ne (z : S.carrier) : (enc S z ≠ enc S 0) ↔ z ≠ 0 :=
    ⟨fun h e => h (congrArg _ e),fun h e => h (enc_injective S e)⟩
  simp only [runGraph,(SetupMachine.run_eq n).1,field,direct_rep,residual_eq S _ _ _ le xs,score_eq S hk G large xs,zeroTest]
  change decide (enc S _ ≠ enc S 0) = _
  simp only [ne]

theorem correct {n k : Nat} (hk : k ≤ n) :
    Correct (List.range (generate n).1.tab.q) (List.range n) k (answer n k) := by
  let S := sampleField n
  have lo : 128 * (n+1) ≤ S.values.length := (sample_bounds n).1
  have big : n ≤ S.values.length := by omega
  have cert := correct_score S.param.ct S.values S.distinct (List.range n) k
    List.nodup_range (by rw [List.length_range]; exact hk) (by rw [List.length_range]; exact lo)
  have h : Correct (List.range S.values.length) (List.range n) k
      (fun G xs => (runGraph n k hk G xs.toArray).val) :=
    transfer S cert (run_eq S hk (generate_eq n) big)
  rw [generate_order]
  have eq : answer n k = (fun G xs => (runGraph n k hk (graph n (matrix n G)) xs.toArray).val) := by
    funext G xs
    rw [answer,solve,dif_pos hk]
  rw [eq]
  exact matrix_correct h


def budget (n k : Nat) :=
  (2^35 + 4201336)*(n+1)^6 + 3912*(n+1)^7*2^k

def width (n k : Nat) := k + 36 + 7*(Nat.log2 (n+1)+1) + 1

/-- Uniform time is bounded for every matrix and tape, including inputs
outside the counting space. No program or table parameter occurs. -/
theorem solve_bound {n k : Nat} (hk : k ≤ n) (a : Array Bool) (xs : Vec) :
    (solve n k a xs).cost ≤ budget n k ∧
    (solve n k a xs).cost ≤ 2^36*(n+1)^7*2^k ∧
    (solve n k a xs).cost < 2^width n k := by
  rw [solve,dif_pos hk]
  have h := charged (graph n a) hk xs
  have s := surviving (graph n a) n k hk
  have hq : (generate n).1.tab.q ≤ (128*(n+1))^2 := by
    rw [generate_order]
    exact (sample_bounds n).2
  exact ⟨Nat.le_trans h (rate_split hk s.1 s.2.1 hq),
    Nat.le_trans h (rate_bound hk s.1 s.2.1 hq),
    Nat.lt_of_le_of_lt h (rate_word_bound hk s.1 s.2.1 hq)⟩

/-- The same definition solve is used for all dimensions. A uniform draw
uses exactly b independent bits. Correct counts the full n²-word tape. -/
theorem uniform_ram (n k : Nat) (hk : k ≤ n) :
    let q := (generate n).1.tab.q
    (∃ b : Nat, q = 2^b) ∧
    128*(n+1) ≤ q ∧ q ≤ (128*(n+1))^2 ∧
    (∀ a xs, (solve n k a xs).cost ≤ budget n k ∧
      (solve n k a xs).cost ≤ 2^36*(n+1)^7*2^k ∧
      (solve n k a xs).cost < 2^width n k) ∧
    Correct (List.range q) (List.range n) k (answer n k) := by
  have h := sample_bounds n
  rw [← generate_order] at h
  exact ⟨⟨(sampleField n).bits,(generate_order n).trans (sampleField n).order⟩,
    h.1,h.2,solve_bound hk,correct hk⟩

end DualColoring.Uniform
