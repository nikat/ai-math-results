import DualColoring.BoundedWalk

/-!
# Fetching the next input of a bounded loop

The decoder runs as a sequence of small steps. A reduction allocates
two pairs. All other bodies receive one pair.
-/
namespace DualColoring.Uniform.Bounded.VM
open Machine (Val)
open Heap

variable {w : Nat} {S T U : Store w} {x y z : Handle w}
  {n k : Word w} {u v s : Val} {b : Bool}

theorem decode_execute {d : Decoder w} {j : Nat} (n k : Word w) (r : Stack w)
    (h : Decodes S d T y j) :
    execute n k j (.decode S d r) = .ret T y r := by
  induction h with
  | halt h => simp only [execute,next,h]
  | more h _ ih => simp only [execute,next,h,ih]

theorem fetch_steps (n k : Word w) {S : Store w} {a : Feed w} {A : Source}
    {x v : Handle w} {s z : Val} (ha : From S a A) (hx : Heap.Rep S x s)
    (hv : Heap.Rep S v z) (hs : Fresh S) (m : Word w) (hm : m.val ≠ 0)
    (hl : m.val ≤ A.length) (f : Code b) (r : Stack w)
    (room : S.top.val + 2*(3+A.extra) < 2^w) :
    let i := Word.minus m (Word.ofNat w 1)
    ∃ T y, Walk n k (.loop S a f x m v r)
      (.enter T f y (.resume a f x i v :: r)) (3+A.extra) ∧
      Progress S T (3+A.extra) ∧ Heap.Rep T y (A.env s (A.fetch i.val) z) := by
  let i := Word.minus m (Word.ofNat w 1)
  have hm' : m ≠ 0 := word_ne hm
  have hi : i.val+1 = m.val := by unfold i; rw [Word.minus_val,Word.ofNat_val]; omega
  cases ha with
  | indices l =>
    obtain ⟨g,p⟩ := mkPair_spec hx (.num i) (by omega)
    refine ⟨_,_,⟨1,by omega,?_⟩,⟨g.toGrowth,g.fresh hs,?_⟩,p⟩
    · simp only [execute,next,if_neg hm',i]
    · rw [g.top_eq]; omega
  | data h =>
    obtain ⟨g,p⟩ := mkPair_spec hx (h.get i (.zero _)) (by omega)
    refine ⟨_,_,⟨1,by omega,?_⟩,⟨g.toGrowth,g.fresh hs,?_⟩,p⟩
    · simp only [execute,next,if_neg hm',i]
    · rw [g.top_eq]; omega
  | reduce h =>
    obtain ⟨a,p⟩ := mkPair_spec (h.get i (.zero _)) hv (by omega)
    obtain ⟨g,q⟩ := mkPair_spec (hx.weaken a.toGrowth.extends_) p (by rw [a.top_eq]; omega)
    refine ⟨_,_,⟨1,by omega,?_⟩,
      ⟨a.toGrowth.trans g.toGrowth,g.fresh (a.fresh hs),?_⟩,q⟩
    · simp only [execute,next,if_neg hm',i]
    · rw [g.top_eq,a.top_eq]; omega
  | bits t ht =>
    simp only [Source.extra,Source.length] at room hl ⊢
    obtain ⟨T,y,d,a,p⟩ := decode_spec hs t i ht (by omega) (by omega)
    obtain ⟨g,q⟩ := mkPair_spec (hx.weaken a.toGrowth.extends_) p (by rw [a.top_eq]; omega)
    refine ⟨_,_,?_,⟨a.toGrowth.trans g.toGrowth,g.fresh (a.fresh hs),?_⟩,q⟩
    · let tail := Frame.decoded t i f x v :: r
      have h : Walk n k (.decode (beginDecode S t i).1 (beginDecode S t i).2 tail)
          (.ret T y tail) (t.val+1) := ⟨_,Nat.le_refl _,decode_execute n k tail d⟩
      exact (h.after.before (s := .loop S (.bits t) f x m v r)
        (by simp only [next,if_neg hm']; rfl)).mono (by omega)
    · rw [g.top_eq,a.top_eq]; omega

end DualColoring.Uniform.Bounded.VM
