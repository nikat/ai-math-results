import DualColoring.BoundedFetch

/-!
# Loop invariant over word memory

The part below the entry pointer stays unchanged. The current result
owns a reserved prefix of exactly as many cells as iterations still to
run, except in reductions where the destination is a single handle.
-/
namespace DualColoring.Uniform.Bounded.VM
open Machine (Val)
open Heap

variable {w : Nat} {S T U : Store w} {x y v : Handle w} {s z u : Val}
  {a : Feed w} {A : Source} {b : Bool} {f : Code b} {n k : Word w}

theorem From.weaken (h : From S a A) (e : Extends S T) : From T a A := by
  cases h with
  | indices l => exact .indices l
  | data g => exact .data (g.weaken e)
  | reduce g => exact .reduce (g.weaken e)
  | bits t g => exact .bits t g

structure Dest (S : Store w) (a : Feed w) (v : Handle w) (z : Val)
    (start i : Nat) : Prop where
  rep : Heap.Rep S v z
  buf : match a with
    | .reduce _ => True
    | _ => Heap.Buffer S v z.v start i

theorem Dest.weaken {start i : Nat} (h : Dest S a v z start i) (g : Growth S T) :
    Dest T a v z start i := by
  have e := h.buf
  refine ⟨h.rep.weaken g.extends_, ?_⟩
  cases a with
  | reduce => trivial
  | _ => exact Heap.Buffer.weaken e g

theorem resume_step (n k : Word w) (ha : From S a A) (h : Growth U S)
    (hs : Fresh S) (i : Word w) (dest : Dest S a v z U.top.val (i.val+1))
    (hy : Heap.Rep S y u) (f : Code b) (x : Handle w) (r : Stack w) :
    ∃ T q, next n k (.ret S y (.resume a f x i v :: r)) = .loop T a f x i q r ∧
      Growth U T ∧ Extends S T ∧ Fresh T ∧ T.top.val = S.top.val ∧
      Dest T a q (A.store u z) U.top.val i.val := by
  cases ha with
  | reduce =>
    exact ⟨S,y,rfl,h,.refl _,hs,rfl,hy,True.intro⟩
  | _ =>
    obtain ⟨e,g⟩ := prepend_spec (vs := z.v) (r := i.val) (start := U.top.val)
      (y := v) dest.buf hy
    exact ⟨_,_,rfl,e.growth h (Nat.le_refl _),e.toExtends,e.fresh hs,
      congrArg Fin.val e.top_eq,g.rep,g⟩

def passes (A : Source) (n k : Word w) (f : Code b) (s : Val) (m : Nat) (z : Val) :=
  ((List.range m).map A.fetch).foldr (A.action n.val k.val f s) z

theorem loop_steps (hf : Sim n k f) (fit : Fits n f) (hk : 2^k.val < 2^w)
    (ha : From S a A) (hx : Heap.Rep S x s) (hs : Fresh S) (g : Growth U S)
    (m : Word w) (hl : m.val ≤ A.length) (dest : Dest S a v z U.top.val m.val)
    (r : Stack w)
    (room : S.top.val + 2*(1+m.val*(4+A.extra+f.rate n.val k.val)) < 2^w) :
    ∃ T y, Walk n k (.loop S a f x m v r) (.ret T y r)
        (1+m.val*(4+A.extra+f.rate n.val k.val)) ∧
      Growth U T ∧ Fresh T ∧
      T.top.val ≤ S.top.val + 2*(1+m.val*(4+A.extra+f.rate n.val k.val)) ∧
      Heap.Rep T y (passes A n k f s m.val z) := by
  generalize he : m.val = j at *
  induction j generalizing S m v z with
  | zero =>
    have hm : m = 0 := Fin.ext he
    subst m
    refine ⟨S,v,?_,g,hs,by omega,dest.rep⟩
    simp only [Nat.zero_mul,Nat.add_zero]
    exact ⟨1,Nat.le_refl _,by simp only [execute,next,if_true]⟩
  | succ j ih =>
    rw [Nat.succ_mul j] at room ⊢
    let i := Word.minus m (Word.ofNat w 1)
    have hi : i.val = j := by unfold i; rw [Word.minus_val,Word.ofNat_val]; omega
    obtain ⟨B,q,p₁,g₁,hq⟩ := fetch_steps n k ha hx dest.rep hs m (by omega)
      (by omega) f r (by omega)
    have t₁ := g₁.top_le
    obtain ⟨C,l,p₂,g₂,hc⟩ := hf fit hk hq g₁.fresh (by omega) (.resume a f x i v :: r)
    have t₂ := g₂.top_le
    have sc := g₁.toGrowth.trans g₂.toGrowth
    have ac := ha.weaken sc.extends_
    have dz := dest.weaken sc
    rw [← hi] at dz
    obtain ⟨D,o,e,gd,ed,fd,td,hd⟩ := resume_step n k ac (g.trans sc) g₂.fresh i dz hc f x r
    have sd := sc.extends_.trans ed
    rw [hi] at hd
    obtain ⟨T,y,p₃,gt,ft,tt,ht⟩ := ih (ha.weaken sd) (hx.weaken sd) fd gd i
      hi (by omega) hd (by omega)
    refine ⟨T,y,?_,gt,ft,by omega,?_⟩
    · have link := p₂.after
      rw [e] at link
      exact ((p₁.trans link).trans p₃).mono (by omega)
    · unfold passes
      rw [List.range_succ,List.map_append,List.foldr_append,List.map_singleton,
        List.foldr_cons,List.foldr_nil]
      change Heap.Rep T y (passes A n k f s j (A.action n.val k.val f s (A.fetch j) z))
      rw [← hi] at ht ⊢
      exact ht

end DualColoring.Uniform.Bounded.VM
