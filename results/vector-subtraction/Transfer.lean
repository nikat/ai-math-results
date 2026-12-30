import Transport
import Small
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {L X Y c i j u v : Int}

-- Either one residue is small or the two are close, including a wrap.
theorem near_residues (hl : 41 ≤ L) (g : v ≤ 4 ∨ v ≤ u ∧ u ≤ v+2) :
    rho (L+2) v ≤ 4 ∨ rho (L+2) u ≤ 4 ∨
    (rho (L+2) v ≤ rho (L+2) u ∧ rho (L+2) u ≤ rho (L+2) v + 2) := by
  by_cases low : v ≤ 4
  · left
    unfold rho
    split
    · omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [rho, if_neg (by omega : ¬u<0), if_neg (by omega : ¬v<0)]
  have a := Int.ediv_add_emod u (L+2)
  have b := Int.ediv_add_emod v (L+2)
  by_cases same : u/(L+2) = v/(L+2)
  · rw [same] at a; omega
  have le := Int.ediv_le_ediv (by omega : 0 < L+2) (by omega : v ≤ u)
  have step := Int.mul_le_mul_of_nonneg_left
    (by omega : v/(L+2)+1 ≤ u/(L+2)) (by omega : 0 ≤ L+2)
  rw [Int.mul_add,Int.mul_one] at step
  have := Int.emod_lt_of_pos v (by omega : 0 < L+2)
  omega

-- Eight forbidden integers for each offset and twelve for the larger
-- residue leave a usable cut among the 29 integers from 6 through 34.
theorem gap_for_all (hl : 41 ≤ L) (X Y : Int) (g : v ≤ 4 ∨ v ≤ u ∧ u ≤ v+2) :
    ∃ c : Int, 6 ≤ c ∧ c+7 ≤ L ∧
      sep c 9 (L+2-X/2) ∧ sep c 9 (L+2-Y/2) ∧
      sep (c-2) 11 (rho (L+2) u) ∧ sep (c-2) 11 (rho (L+2) v) := by
  let t := max (rho (L+2) u) (rho (L+2) v)
  obtain ⟨c,lo,hi,h⟩ := find_cut 6 [(L+2-X/2-8,8),(L+2-Y/2-8,8),(t-10,12)]
  simp [List.forall_mem_cons,misses,t] at h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hi
  have := near_residues hl g
  refine ⟨c,lo,by omega,?_⟩
  unfold sep
  omega

theorem off_inv (hc : 2 ≤ c) (he : c+7 ≤ L)
    (hX : Off (L+2) X) (ha : sep c 9 (L+2-X/2)) :
    ∃ x, Off L x ∧ sep c 7 (L-x/2) ∧ offPlus L c x = X := by
  unfold Off at hX
  rcases ha with h|h
  · refine ⟨X-4,?_,?_,?_⟩
    · unfold Off; omega
    · unfold sep; omega
    · unfold offPlus; split <;> omega
  · refine ⟨X,?_,?_,?_⟩
    · unfold Off; omega
    · unfold sep; omega
    · unfold offPlus; split <;> omega

theorem pullA (hl : 41 ≤ L) (hc : 2 ≤ c) (he : c+7 ≤ L)
    (hx : Off L X) (hy : Off L Y) (ax : sep c 7 (L-X/2)) (ay : sep c 7 (L-Y/2))
    (ri : Rel L c i u) (rj : Rel L c j v) (advance : Rel L c (j+2) (v+2))
    (g : condA (L+2) (offPlus L c X) (offPlus L c Y) u v) : condA L X Y i j := by
  have a := ri.lt rj hl
  have b := rj.lt ri hl
  have d := ri.lt advance hl
  unfold condA at *
  unfold offPlus at g
  unfold Off at hx hy
  unfold sep at ax ay
  split at g <;> split at g <;> omega

theorem Rel.short (hl : 41 ≤ L) (hc : 6 ≤ c) (hi : i ≤ 4) : Rel L c i i := by
  by_cases h : i ≤ 2
  · exact .small hl (by omega) h
  exact .of_parts hl 0 i (by simp [sep,up,show i ≤ c by omega]; omega)

theorem Rel.boundary (hl : 41 ≤ L) (hc : 6 ≤ c) (ri : Rel L c i u)
    (rj : Rel L c j v) (hv : v ≤ 4) (lo : 0 ≤ v) (le : v ≤ u) :
    j = v ∧ 0 ≤ i ∧
    (condB (L+2) u v → condB L i j) ∧ (failsB (L+2) u v → failsB L i j) := by
  have fixed : Rel L c v v := .short hl hc hv
  have je : j = v := by have := rj.lt fixed hl; have := fixed.lt rj hl; omega
  have order := ri.lt rj hl
  have two : Rel L c 2 2 := .short hl hc (by decide)
  have start : Rel L c L (L+2) := .of_parts hl 1 0 (by simp [sep,up,show 0 ≤ c by omega]; omega)
  have next : Rel L c (L+1) (L+2+1) := .of_parts hl 1 1 (by simp [sep,up,show 1 ≤ c by omega]; omega)
  have top : Rel L c (2*L) (2*(L+2)) := .of_parts hl 2 0 (by simp [sep,up,show 0 ≤ c by omega]; omega)
  have a := ri.lt two hl
  have b := ri.lt start hl
  have d := ri.lt next hl
  have e := top.lt ri hl
  have f := ri.lt (rj.blocks hl (by omega)) hl
  unfold condB failsB
  omega

theorem box_rel (hl : 41 ≤ L) (hc : 2 ≤ c)
    (h : Rel L c i u) (hu : Box (L+2) u) : Box L i := by
  unfold Box lim at *
  have endpt : Rel L c (6*L) (6*(L+2)) :=
    .of_parts hl 6 0 (by simp [sep,up,show 0 ≤ c by omega]; omega)
  have := h.lt (.small hl hc (by decide : (-10:Int) ≤ 2)) hl
  have := endpt.lt h hl
  omega

theorem transport (hb : Expand game 41) (hl : 41 ≤ L) (ho : L%2=1)
    (hc : 2 ≤ c) (he : c+7 ≤ L)
    (hx : Off L X) (hy : Off L Y) (ax : sep c 7 (L-X/2)) (ay : sep c 7 (L-Y/2))
    (ri : Rel L c i u) (rj : Rel L c j v)
    (bi : Box L i) (bj : Box L j) :
    atIndex L X Y i j = atIndex (L+2) (offPlus L c X) (offPlus L c Y) u v := by
  unfold Box lim at bi bj
  rw [←ri.2,←rj.2]
  exact insertion_if hb hl ho hx hy (by omega) (by omega) (by omega) he ax ay ri.1 rj.1

theorem live_first (hl : 41 ≤ L) (hx : Off L X)
    (ha : condA L X Y i j) (ne : atIndex L X Y i j ≠ 4) : 0 ≤ i := by
  apply Classical.byContradiction
  intro neg
  unfold condA at ha
  unfold Off at hx
  have h := Int.mul_le_mul_of_nonneg_left (by omega : j ≤ -1) (by omega : 0 ≤ 2*L-1)
  rw [Int.mul_neg,Int.mul_one] at h
  apply ne
  unfold atIndex
  rw [sg.eq_1,if_pos (by omega)]

theorem transfer (hb : Expand game 41) (hl : 41 ≤ L) (ho : L%2=1)
    (old : Window L) : Window (L+2) := by
  intro X Y u v hx hy hu hv
  by_cases edge : v ≤ 4 ∨ v ≤ u ∧ u ≤ v+2
  case neg =>
    refine ⟨?_,?_,?_⟩ <;> simp only [edgeA,condA,condB,failsB] <;> intros <;> omega
  obtain ⟨c,h6,he,ga,gb,si,sj⟩ := gap_for_all hl X Y edge
  have hc : 2 ≤ c := by omega
  obtain ⟨x,hx',ax,ex⟩ := off_inv hc he hx ga
  obtain ⟨y,hy',ay,ey⟩ := off_inv hc he hy gb
  obtain ⟨i,ri,ri2⟩ := rel_inv hl hc he si
  obtain ⟨j,rj,rj2⟩ := rel_inv hl hc he sj
  have bi := box_rel hl hc ri hu
  have bj := box_rel hl hc rj hv
  have prev := old x y i j hx' hy' bi bj
  have start := transport hb hl ho hc he hx' hy' ax ay ri rj bi bj
  subst X
  subst Y
  have shifted (bounds : 0 ≤ i ∧ 0 ≤ j ∧ i ≤ 2*L+3 ∧ j ≤ 4) :
      atIndex L x y (i+(2*L+2)) (j+(2*L+2)) =
        atIndex (L+2) (offPlus L c x) (offPlus L c y) (u+(2*(L+2)+2)) (v+(2*(L+2)+2)) := by
    have di := ri2.blocks hl (by omega)
    have dj := rj2.blocks hl (by omega)
    rw [show i+2+2*L = i+(2*L+2) by omega, show u+2+2*(L+2) = u+(2*(L+2)+2) by omega] at di
    rw [show j+2+2*L = j+(2*L+2) by omega, show v+2+2*(L+2) = v+(2*(L+2)+2) by omega] at dj
    exact transport hb hl ho hc he hx' hy' ax ay di dj
      (by unfold Box lim; omega) (by unfold Box lim; omega)
  refine ⟨?_,?_,?_⟩
  · intro ei ej h ne
    have a := pullA hl hc he hx' hy' ax ay ri rj rj2 h
    have n : atIndex L x y i j ≠ 4 := by rw [start]; exact ne
    have nn := live_first hl hx' a n
    have di := ri.blocks hl nn
    have ub : Rel L c (4*L) (4*(L+2)) :=
      .of_parts hl 4 0 (by simp [sep,up,show 0 ≤ c by omega]; omega)
    have top : i ≤ 4*L := by have := ub.lt ri hl; omega
    have ed : edgeA i j := by
      have := (Rel.small hl hc (by decide : (0:Int) ≤ 2)).lt rj hl
      have := rj2.lt ri hl
      unfold edgeA at *
      omega
    exact start.symm.trans ((prev.1 top ed a n).trans
      (transport hb hl ho hc he hx' hy' ax ay di rj2
        (by unfold Box lim; omega) (by unfold Box lim; unfold condA at a; unfold Box at bj; omega)))
  · intro hv g
    obtain ⟨eq,nn,good,_⟩ := ri.boundary hl h6 rj hv g.1 g.2.1
    have b := good g
    exact start.symm.trans ((prev.2.1 (by omega) b).trans
      (shifted (by unfold condB at b; omega)))
  · intro xx yy g
    obtain ⟨eq,nn,_,bad⟩ := ri.boundary hl h6 rj (by unfold failsB at g; omega)
      (by unfold failsB at g; omega) (by unfold failsB at g; omega)
    have b := bad g
    have ex : x = 2*L-2 := by unfold Off at hx'; unfold offPlus at xx; split at xx <;> omega
    have ey : y = 2 := by unfold Off at hy'; unfold offPlus at yy; split at yy <;> omega
    rw [←start,←shifted (by unfold failsB at b; omega)]
    exact prev.2.2 ex ey b

-- Propagate an assertion through the odd sizes after its finite base.
theorem propagate {P : Int → Prop} {lo : Int} (bound : lo ≤ 41)
    (base : ∀ L : Int, lo ≤ L → L ≤ 41 → L%2=1 → P L)
    (next : ∀ {L : Int}, 41 ≤ L → L%2=1 → P L → P (L+2))
    (L : Int) (hl : lo ≤ L) (ho : L%2=1) : P L := by
  induction eq : L.toNat using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases small : L ≤ 41
    · exact base L hl small ho
    have w := ih (L-2).toNat (by omega) (L-2) (by omega) (by omega) rfl
    have r := next (by omega : 41 ≤ L-2) (by omega) w
    rwa [show L-2+2=L by omega] at r

theorem all_windows (hb : Expand game 41) (hw : SmallWindows)
    (L : Int) (hl : 3 ≤ L) (ho : L%2=1) : Window L :=
  propagate (by decide : (3:Int) ≤ 41) hw (transfer hb) L hl ho

end Grundy
