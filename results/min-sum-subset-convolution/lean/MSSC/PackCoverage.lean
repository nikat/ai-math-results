import MSSC.PackCoverageSound
import MSSC.PackCoverageSplit

/-! Exact coverage by the finite menu at every address width. Each
disjoint input pair occurs among the true cells and cuts. Repetitions
in the menu do not introduce invalid pairs. -/
namespace MSSC.Edition2.Dense.Pattern.Coverage
open Block Masks Covering Covering.Quota Combinations Kron

variable {m d r : Nat} {p : Sheet m d r}

/-- Rank the ordinary union and the first mask within it. The other
indices use the prefix cell and the two low-first digit codes. -/
theorem assemble (v : Pattern p) (g : v.Front) (y : Cell v.D v.X v.Y)
    (a : p.Tests v.b) (b : p.Cuts v.b) :
    ∃ c : v.Place, ∃ u : v.Part,
      v.A c u = v.first g.I y.I (p.source 0 a b) ∧
      v.B c u = v.second g.J y.J (p.partner a b) := by
  have small := Nat.xor_lt_two_pow y.wI y.wJ
  have wt : ones v.D (y.I ^^^ y.J) = v.X+v.Y := by
    rw [← Masks.union_count y.empty.sum,y.aI,y.aJ]
  have fit := fits_of_union y.empty.sum y.wI y.aI
  let s : Fin (ways v.D (v.X+v.Y)) := ⟨_,rank_lt small wt⟩
  let e : Fin (ways (v.X+v.Y) v.X) := ⟨number v.D (y.I ^^^ y.J) v.X y.I,
    by have h := fit.index; rwa [wt] at h⟩
  let c : v.Place := pairFin (pairFin g.index (Little.code a)) s
  let u : v.Part := pairFin e (Little.code b)
  have hg : v.front c = g := by
    rw [front,show leftFin (leftFin c) = g.index by
      simp only [c,leftFin_pairFin],g.get_index]
  have ha : v.blocks c = a := by
    simp only [blocks,c,leftFin_pairFin,rightFin_pairFin,Little.digits_code]
  have hb : v.localCuts u = b := by
    simp only [localCuts,u,rightFin_pairFin,Little.digits_code]
  have hs : v.unionMask c = y.I ^^^ y.J := by
    simp only [unionMask,c,rightFin_pairFin,s,unrank_rank small wt]
  have hu : v.U c u = y.I := by
    rw [U,hs,show leftFin u = e from leftFin_pairFin ..]
    exact fit.restore
  have hv : v.V c u = y.J := by
    rw [V,hs,hu,Nat.xor_comm y.I y.J,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  exact ⟨c,u,by rw [A,hg,hu,ha,hb],by rw [B,hg,hv,ha,hb]⟩

variable {D : Design} (s : Profile.Sample D)

theorem from_order (slots : List Nat) (ok : (List.range s.n).Perm slots) (t : Nat)
    {w : Rows.Word} (len : w.length = s.n)
    (h : Arranged (s.target.shape s.kind) (readOrder slots w)) :
    let v := s.pattern slots ok t
    ∃ c : v.Place, ∃ u : v.Part, v.A c u = mask 0 w ∧ v.B c u = mask 1 w := by
  let v := s.pattern slots ok t
  change Arranged (Rows.form s.I s.J s.Z :: Rows.form s.X s.Y s.W ::
    Rows.form s.free 0 0 :: List.replicate s.b s.kind) (readOrder slots w) at h
  obtain ⟨g,xs,e,a,h⟩ := h
  obtain ⟨y,ys,rfl,b,h⟩ := h
  obtain ⟨f,z,rfl,k,h⟩ := h
  have frozen : f = List.replicate s.free 0 := by
    apply List.perm_replicate.mp
    simpa only [Rows.form,List.replicate_zero,List.append_nil] using k
  subst f
  have gl : g.length = v.z.n := a.length_eq.trans (Rows.form_length ..)
  have yl : y.length = v.D := b.length_eq.trans (Rows.form_length ..)
  let G : v.Front := cellOf g gl ((a.count_eq 0).trans (Rows.form_zero ..))
    ((a.count_eq 1).trans (Rows.form_one ..))
  let Y : Cell v.D v.X v.Y := cellOf y yl ((b.count_eq 0).trans (Rows.form_zero ..))
    ((b.count_eq 1).trans (Rows.form_one ..))
  obtain ⟨localC,localU,x₁,x₂⟩ := cover_letters s h
  obtain ⟨c,u,h₁,h₂⟩ := assemble v G Y localC localU
  have wlen : w.length = v.n := len.trans (s.pattern_length slots ok t).symm
  have recover (i : Tint) : v.perm.push (mask i g + 2^v.z.n *
      (mask i y + 2^v.D * (mask i (List.replicate s.free 0) + 2^s.free * mask i z))) = mask i w := by
    have q := push_read v.perm wlen i
    change v.perm.push (mask i (readOrder slots w)) = mask i w at q
    rwa [e,mask_append,mask_append,mask_append,gl,yl,List.length_replicate] at q
  refine ⟨c,u,h₁.trans ?_,h₂.trans ?_⟩
  · have q := recover 0
    rw [(mask_frozen s.free).1,← x₁] at q
    exact q
  · have q := recover 1
    rw [(mask_frozen s.free).2,← x₂] at q
    exact q

theorem complete {k : Nat} (large : s.height k ^ 2 ≤ s.n) (t A B : Nat)
    (ha : A < 2^s.n) (hb : B < 2^s.n) (ia : ones s.n A = s.i)
    (jb : ones s.n B = s.j) (disj : Masks.Apart s.n A B) :
    ∃ i < (s.menu large).count,
      let v := s.pattern ((s.menu large).select i) (s.menu_valid large i) t
      ∃ c : v.Place, ∃ u : v.Part, v.A c u = A ∧ v.B c u = B := by
  obtain ⟨a,b⟩ := masks_of_colours ha hb disj
  obtain ⟨i,hi,h⟩ := s.menu_complete large _ (colours_type s a b ia jb)
  refine ⟨i,hi,?_⟩
  have q := from_order s _ (s.menu_valid large i) t (colours_length _ _ _) h
  rwa [a,b] at q

/-- Exact support, including the destination of each pair. -/
theorem covers_iff {k : Nat} (large : s.height k ^ 2 ≤ s.n) (t A B S : Nat) :
    (∃ i < (s.menu large).count,
      let v := s.pattern ((s.menu large).select i) (s.menu_valid large i) t
      ∃ c : v.Place, ∃ u : v.Part, v.A c u = A ∧ v.B c u = B ∧ v.T c = S) ↔
    A < 2^s.n ∧ B < 2^s.n ∧ ones s.n A = s.i ∧ ones s.n B = s.j ∧
      Masks.Apart s.n A B ∧ S = A ^^^ B := by
  constructor
  · rintro ⟨i,_,c,u,rfl,rfl,rfl⟩
    have h := valid s _ (s.menu_valid large i) t c u
    exact ⟨h.first,h.second,h.left,h.right,h.apart,h.xor_eq.symm⟩
  · rintro ⟨ha,hb,ia,jb,disj,rfl⟩
    obtain ⟨i,hi,c,u,x,y⟩ := complete s large t A B ha hb ia jb disj
    have h := valid s _ (s.menu_valid large i) t c u
    exact ⟨i,hi,c,u,x,y,by rw [← x,← y,h.xor_eq]⟩

end MSSC.Edition2.Dense.Pattern.Coverage
