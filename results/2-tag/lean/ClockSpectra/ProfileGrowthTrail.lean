import ClockSpectra.ProfileGrowthBase

/-!
# A finite trail forcing an unbounded sequence of prefixes

If one block maps a word u to u ++ v, the next block extends it by the
section of v at the output of u. A closed set of pairs (v, output)
with nonempty words ensures that this continues indefinitely.
-/
namespace ClockSpectra.Profile.Growth

variable {g : Pair} {w v p : Word}

private theorem root_join (g : Pair) (a b : Word) :
    root g (a ++ b) = (root g a ^^ root g b) := by
  induction a with
  | nil => simp [root]
  | cons i a ih => simp [root,ih]

theorem out_join (g : Pair) (u v p : Word) :
    out g (u ++ v) p = out g v (out g u p) := by
  induction p generalizing u v with
  | nil => rfl
  | cons x p ih =>
    simp only [out,child_join,root_join,ih,Bool.xor_assoc]

abbrev Node := Word × Word
def advance (g : Pair) (e : Node) := (image g e.1 e.2,out g e.1 e.2)

def orbit (g : Pair) : Nat → Node → List Node
  | 0, _ => []
  | n+1, e => e :: orbit g n (advance g e)

def trail (g : Pair) (w v p : Word) : Bool :=
  let start := (v,out g w p)
  let S := orbit g 12 start
  image g w p == w ++ v && S.all (fun e => !e.1.isEmpty && decide (advance g e ∈ S))

theorem trail_sound (h : trail g w v p = true) : ¬limited g := by
  let start := (v,out g w p)
  let S := orbit g 12 start
  have h' : image g w p = w ++ v ∧
      ∀ e ∈ S, e.1 ≠ [] ∧ advance g e ∈ S := by
    simpa only [trail,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
      Bool.not_eq_true',List.isEmpty_eq_false_iff,decide_eq_true_eq] using h
  have hs : start ∈ S := List.mem_cons_self
  have paths (n : Nat) : ∃ q u t : Word, n ≤ u.length ∧ image g w q = u ∧
      image g u p = u ++ t ∧ (t,out g u p) ∈ S := by
    induction n with
    | zero => exact ⟨[],w,v,Nat.zero_le _,rfl,h'.1,hs⟩
    | succ n ih =>
      obtain ⟨q,u,t,hg,hu,he,hs'⟩ := ih
      obtain ⟨ht,hn⟩ := h'.2 _ hs'
      have hp : 0 < t.length := List.length_pos_iff.mpr ht
      refine ⟨q++p,u++t,image g t (out g u p),?_,?_,?_,?_⟩
      · rw [List.length_append]; omega
      · rw [image_seq,hu,he]
      · rw [image_join,he]
      · rw [out_join]; exact hn
  intro lim
  obtain ⟨N,hN⟩ := lim w
  obtain ⟨q,u,t,hg,hu,_⟩ := paths (N+1)
  have hv := hN q
  rw [hu] at hv
  omega

end ClockSpectra.Profile.Growth
