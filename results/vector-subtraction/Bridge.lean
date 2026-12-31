import Game
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem expand_game_if (hb : Expand game 41) (L : Int) (hL : 41 ≤ L)
    (ho : L % 2 = 1) : Expand game L :=
  insertion_of_base game_law hb hL ho

/-- Normal coordinates from the note. -/
def axis (L X i : Int) : Axis :=
  ⟨L-X/2, X%2, if i < 0 then 0 else i/L, if i < 0 then i else i%L⟩

def rho (L i : Int) := if i < 0 then 0 else i%L

def offPlus (L c X : Int) := if L-X/2 ≤ c then X+4 else X

def idxPlus (L c i : Int) :=
  if i < 0 then i else i + 2*(i/L) + (if i%L ≤ c then 0 else 2)

/-- Read a board at (X,Y)+i(2,b)+j(b,2) with b=2L-1. -/
def atIndex (L X Y i j : Int) :=
  sg (2*L-1) (X+2*i+(2*L-1)*j) (Y+(2*L-1)*i+2*j)

variable {L X Y i j c : Int}

theorem axis_ok (hL : 41 ≤ L) (hX : 0 ≤ X ∧ X < 2*L-1) (hi : -10 ≤ i ∧ i ≤ 6*L) :
    (axis L X i).ok L := by
  have h0 : 0 < L := by omega
  have r1 := Int.emod_nonneg i (show L ≠ 0 by omega)
  have r2 := Int.emod_lt_of_pos i h0
  have q1 : 0 ≤ i → 0 ≤ i/L := fun h => Int.ediv_nonneg h (by omega)
  have q2 := (Int.ediv_lt_iff_lt_mul h0).mpr (show i < 7*L by omega)
  have q6 : i/L = 6 → i%L = 0 := by
    intro eq
    have h := Int.ediv_add_emod i L
    rw [eq] at h
    omega
  unfold axis Axis.ok
  simp only
  split <;> omega

theorem axis_gap (hc : 0 ≤ c) (hA : sep c 7 (L-X/2)) (hr : sep c 7 (rho L i)) :
    (axis L X i).gap c 7 := by
  refine ⟨hA,?_⟩
  simp only [axis,sep,rho] at hr ⊢
  split <;> split at hr <;> omega

theorem original (L X i : Int) :
    (axis L X i).off L = X ∧ (axis L X i).idx L = i := by
  have h := Int.ediv_add_emod i L
  rw [Int.mul_comm L] at h
  simp only [axis, Axis.off, Axis.idx]
  split <;> (try simp only [Int.zero_mul]) <;> omega

theorem enlarged (L X i c : Int) (hc : 0 ≤ c) :
    ((axis L X i).lift c).off (L+2) = offPlus L c X ∧
    ((axis L X i).lift c).idx (L+2) = idxPlus L c i := by
  have h := Int.ediv_add_emod i L
  rw [Int.mul_comm L] at h
  constructor
  · simp only [axis,Axis.lift,Axis.off,up,offPlus]
    split <;> omega
  · by_cases hi : i < 0
    · simp [axis,Axis.lift,Axis.idx,idxPlus,up,hi,show i ≤ c by omega]
    · simp only [axis,Axis.lift,Axis.idx,idxPlus,if_neg hi,up,Int.mul_add]
      split <;> omega

theorem raw_eq (L X Y i j : Int) :
    game L (axis L X i) (axis L Y j) = atIndex L X Y i j := by
  simp only [game,coord,atIndex,(original L X i).1,(original L X i).2,
    (original L Y j).1,(original L Y j).2]
  congr 1 <;> omega

theorem raw_lift (L X Y i j c : Int) (hc : 0 ≤ c) :
    game (L+2) ((axis L X i).lift c) ((axis L Y j).lift c) =
    atIndex (L+2) (offPlus L c X) (offPlus L c Y) (idxPlus L c i) (idxPlus L c j) := by
  simp only [game,coord,atIndex,(enlarged L X i c hc).1,(enlarged L X i c hc).2,
    (enlarged L Y j c hc).1,(enlarged L Y j c hc).2]
  congr 1 <;> omega

theorem insertion_if (hb : Expand game 41)
    (hL : 41 ≤ L) (ho : L % 2 = 1)
    (hX : 0 ≤ X ∧ X < 2*L-1) (hY : 0 ≤ Y ∧ Y < 2*L-1)
    (hi : -10 ≤ i ∧ i ≤ 6*L) (hj : -10 ≤ j ∧ j ≤ 6*L)
    (hc : 0 ≤ c) (he : c+7 ≤ L)
    (a : sep c 7 (L-X/2)) (b : sep c 7 (L-Y/2))
    (u : sep c 7 (rho L i)) (v : sep c 7 (rho L j)) :
    atIndex L X Y i j =
    atIndex (L+2) (offPlus L c X) (offPlus L c Y) (idxPlus L c i) (idxPlus L c j) := by
  have h := expand_game_if hb L hL ho _ _ c (axis_ok hL hX hi) (axis_ok hL hY hj)
    hc he (axis_gap hc a u) (axis_gap hc b v)
  unfold Agree at h
  rwa [raw_eq,raw_lift L X Y i j c hc] at h

#print axioms insertion_if
end Grundy
