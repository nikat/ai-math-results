import Transport
import Small
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {L X Y c i j u v : Int}

theorem reserve_window (hL : L ≥ 51) (x y : Axis) :
    ∃ d : Int, 0 ≤ d ∧ d+11 ≤ L ∧ x.gap d 11 ∧ y.gap d 11 := by
  have H : ∀ a b e f : Int, ∃ d : Int, 0 ≤ d ∧ d+11 ≤ L ∧
      sep d 11 a ∧ sep d 11 b ∧ sep d 11 e ∧ sep d 11 f := by
    intro a b e f
    by_cases h0 : sep 0 11 a ∧ sep 0 11 b ∧ sep 0 11 e ∧ sep 0 11 f
    · exact ⟨0, by omega, by omega, h0⟩
    by_cases h1 : sep 10 11 a ∧ sep 10 11 b ∧ sep 10 11 e ∧ sep 10 11 f
    · exact ⟨10, by omega, by omega, h1⟩
    by_cases h2 : sep 20 11 a ∧ sep 20 11 b ∧ sep 20 11 e ∧ sep 20 11 f
    · exact ⟨20, by omega, by omega, h2⟩
    by_cases h3 : sep 30 11 a ∧ sep 30 11 b ∧ sep 30 11 e ∧ sep 30 11 f
    · exact ⟨30, by omega, by omega, h3⟩
    refine ⟨40, by omega, by omega, ?_⟩
    unfold sep at *
    omega
  obtain ⟨d,h,h',ha,ht,hb,hu⟩ := H x.a x.t y.a y.t
  exact ⟨d,h,h',⟨ha,ht⟩,hb,hu⟩

theorem gap_for_all (hl : 49 ≤ L) (X Y u v : Int) :
    ∃ c : Int, 2 ≤ c ∧ c+7 ≤ L ∧
      sep (c-2) 11 (L+2-X/2) ∧ sep (c-2) 11 (L+2-Y/2) ∧
      sep (c-2) 11 (rho (L+2) u) ∧ sep (c-2) 11 (rho (L+2) v) := by
  obtain ⟨d,hd,he,⟨a,b⟩,⟨e,f⟩⟩ := reserve_window (L:=L+2) (by omega)
    ⟨L+2-X/2,0,0,rho (L+2) u⟩ ⟨L+2-Y/2,0,0,rho (L+2) v⟩
  refine ⟨d+2,by omega,by omega,?_⟩
  rw [show d+2-2=d by omega]
  exact ⟨a,e,b,f⟩

theorem off_inv (hc : 2 ≤ c) (he : c+7 ≤ L)
    (hX : Off (L+2) X) (ha : sep (c-2) 11 (L+2-X/2)) :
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

theorem pullA (hl : 49 ≤ L) (hc : 2 ≤ c) (he : c+7 ≤ L)
    (hx : Off L X) (hy : Off L Y) (ax : sep c 7 (L-X/2)) (ay : sep c 7 (L-Y/2))
    (ri : Rel L c 2 i u) (rj : Rel L c 2 j v)
    (g : condA (L+2) (offPlus L c X) (offPlus L c Y) u v) : condA L X Y i j := by
  have a := ri.relax.lt rj.relax hl
  have b := rj.relax.lt ri.relax hl
  have d := ri.relax.lt (rj.step2 hl hc he 2 (by decide) (by decide)) hl
  unfold condA at *
  unfold offPlus at g
  unfold Off at hx hy
  unfold sep at ax ay
  split at g <;> split at g <;> omega

theorem pullB (hl : 49 ≤ L) (hc : 2 ≤ c)
    (ri : Rel L c 2 i u) (rj : Rel L c 2 j v)
    (g : condB (L+2) u v) : condB L i j := by
  have a := ri.relax.two hl hc g.1
  have b := rj.relax.two hl hc g.2.1
  exact ⟨a,b,(ri.relax.lt (rj.relax.blocks (by omega)) hl).mpr g.2.2.1,
    (rj.relax.lt (ri.relax.blocks (by omega)) hl).mpr g.2.2.2⟩

theorem large_lim (h : 49 ≤ L) : lim L = 6*L := by unfold lim; omega

theorem box_rel (hl : 49 ≤ L) (hc : 2 ≤ c)
    (h : Rel L c 0 i u) (hu : Box (L+2) u) : Box L i := by
  unfold Box at *
  rw [large_lim hl]
  rw [large_lim (by omega)] at hu
  exact ⟨h.low hl hu.1,h.high hl hc hu.2⟩

theorem transport (hb : Expand game 49) (hl : 49 ≤ L) (ho : L%2=1)
    (hc : 2 ≤ c) (he : c+7 ≤ L)
    (hx : Off L X) (hy : Off L Y) (ax : sep c 7 (L-X/2)) (ay : sep c 7 (L-Y/2))
    (ri : Rel L c 0 i u) (rj : Rel L c 0 j v)
    (bi : Box L i) (bj : Box L j) :
    atIndex L X Y i j = atIndex (L+2) (offPlus L c X) (offPlus L c Y) u v := by
  obtain ⟨si,ei⟩ := ri.insert hl hc
  obtain ⟨sj,ej⟩ := rj.insert hl hc
  unfold Box at bi bj
  rw [large_lim hl] at bi bj
  rw [←ei,←ej]
  exact insertion_if hb hl ho hx hy bi bj (by omega) he ax ay si sj

theorem live_first (hl : 49 ≤ L) (hx : Off L X)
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

theorem transfer (hb : Expand game 49) (hl : 49 ≤ L) (ho : L%2=1)
    (old : Window L) : Window (L+2) := by
  intro X Y u v hx hy hu hv
  obtain ⟨c,hc,he,ga,gb,si,sj⟩ := gap_for_all hl X Y u v
  obtain ⟨x,hx',ax,ex⟩ := off_inv hc he hx ga
  obtain ⟨y,hy',ay,ey⟩ := off_inv hc he hy gb
  obtain ⟨i,ri⟩ := rel_inv hl hc he si
  obtain ⟨j,rj⟩ := rel_inv hl hc he sj
  have bi := box_rel hl hc ri.relax hu
  have bj := box_rel hl hc rj.relax hv
  have prev := old x y i j hx' hy' bi bj
  have start := transport hb hl ho hc he hx' hy' ax ay ri.relax rj.relax bi bj
  subst X
  subst Y
  constructor
  · intro ei ej h ne
    have a := pullA hl hc he hx' hy' ax ay ri rj h
    have n : atIndex L x y i j ≠ 4 := by rw [start]; exact ne
    have nn := live_first hl hx' a n
    have di := ri.relax.blocks nn
    have dj := rj.step2 hl hc he 2 (by decide) (by decide)
    have bu := box_rel hl hc di ⟨by have := hu.1; omega,ei⟩
    have bv := box_rel hl hc dj ⟨by have := hv.1; omega,ej⟩
    exact start.symm.trans ((prev.1 bu.2 bv.2 a n).trans
      (transport hb hl ho hc he hx' hy' ax ay di dj bu bv))
  · intro ei ej h
    have b := pullB hl hc ri rj h
    have di := (ri.step2 hl hc he 2 (by decide) (by decide)).blocks (by have := b.1; omega)
    have dj := (rj.step2 hl hc he 2 (by decide) (by decide)).blocks (by have := b.2.1; omega)
    rw [show i+2+2*L = i+(2*L+2) by omega, show u+2+2*(L+2) = u+(2*(L+2)+2) by omega] at di
    rw [show j+2+2*L = j+(2*L+2) by omega, show v+2+2*(L+2) = v+(2*(L+2)+2) by omega] at dj
    have bu := box_rel hl hc di ⟨by have := hu.1; omega,ei⟩
    have bv := box_rel hl hc dj ⟨by have := hv.1; omega,ej⟩
    exact start.symm.trans ((prev.2 bu.2 bv.2 b).trans
      (transport hb hl ho hc he hx' hy' ax ay di dj bu bv))

theorem all_windows (hb : Expand game 49) (hw : SmallWindows)
    (L : Int) (hl : 3 ≤ L) (ho : L%2=1) : Window L := by
  generalize eq : L.toNat = n
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases small : L ≤ 49
    · exact hw L hl small ho
    have w := ih (L-2).toNat (by omega) (L-2) (by omega) (by omega) rfl
    have r := transfer hb (by omega : 49 ≤ L-2) (by omega) w
    rwa [show L-2+2=L by omega] at r
end Grundy
