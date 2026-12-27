import Guard.Phases

/-!
Exact restart on an all-zero word.
The collector leaves z+3 pairs O, including the guard. The marked transition
starts a seven-step setup. Each of the z+2 paid steps of drain costs ten
moves and the final exhausted step costs nine. The output is [z+2].
-/

set_option autoImplicit false

namespace Guard
open BeeperPA

private theorem collect (n : Nat) (b : Int) (lr : List Bool) :
    runFrom M25 (2*n) (KR 22 b lr (cells (List.replicate n .pU))) =
      KR 22 (b + 2 * ↑n) (rc (List.replicate n .pO) ++ lr) [] := by
  induction n generalizing b lr with
  | zero => simp [rc]
  | succ n ih =>
    rw [Nat.mul_succ, List.replicate_succ, cells_cons]
    dsimp only [fb, sb]
    rw [runFrom_succ,
        step_KR_R (q := 22) (x := true) rfl,
        runFrom_succ,
        step_KR_R (q := 10) (x := true) rfl]
    rw [ih, List.replicate_succ, rc_cons, List.append_assoc,
        show b + 1 + 1 + 2 * ↑n = b + 2 * ↑(n+1) by omega]
    rfl

private theorem before_mark (z : Nat) (h : Int) :
    runFrom M25 (2*z + 6) (D25 (List.replicate z 0) h) =
      KR 22 (h + 2*↑(z+2)) (rc (List.replicate (z+2) .pO) ++ [true,false]) [] := by
  unfold D25
  rw [DSeq25_eq_KR, encSeq25_allZero, show 2*z + 2 = 2*(z+1) by omega,
    ← cells_replicate_pU, show 2*z+6 = 2*(z+1)+4 by omega]
  rw [runFrom_succ,
      step_KR_L (q := 2) (x := false) rfl,
      ← KL_padL 19 _ [] _, List.nil_append,
      runFrom_succ,
      step_KL_R (q := 19) (x := false) rfl,
      runFrom_succ,
      step_KR_R (q := 22) (x := true) rfl,
      runFrom_succ,
      step_KR_R (q := 10) (x := true) rfl]
  rw [collect, show h + 1 + 1 + 2 * ↑(z+1) = h + 2 * ↑(z+2) by omega]
  conv => rhs; rw [List.replicate_succ, rc_cons, List.append_assoc]
  rw [← KR_padL 22 _ (rc (List.replicate (z+1) .pO) ++ [true,false,true]), List.append_assoc]
  rfl

private theorem author (b : Int) (lr : List Bool) :
    runFrom M25 7 (KR 22 b lr []) =
      KL 6 b lr [false,true,true,true] := by
  rw [← KR_padR 22 _ _ [], List.nil_append,
      runFrom_succ,
      step_KR_R (q := 22) (x := false) rfl,
      ← KR_padR 23 _ _ [], List.nil_append,
      runFrom_succ,
      step_KR_R (q := 23) (x := false) rfl,
      ← KR_padR 24 _ _ [], List.nil_append,
      runFrom_succ,
      step_KR_R (q := 24) (x := false) rfl,
      ← KR_padR 4 _ _ [], List.nil_append,
      runFrom_succ,
      step_KR_L (q := 4) (x := false) rfl,
      runFrom_succ,
      step_KL_L (q := 5) (x := true) rfl,
      runFrom_succ,
      step_KL_L (q := 2) (x := false) rfl,
      runFrom_succ,
      step_KL_L (q := 19) (x := true) rfl]
  rw [runFrom_zero, show b + 1 + 1 + 1 - 1 - 1 - 1 = b by omega]

/-- v is the value bit of the pair whose leading bit is temporarily clear. -/
private theorem drain (n : Nat) (b : Int) (v : Bool) (r : List Bool) :
    runFrom M25 (10*n+9)
      (KL 6 b (rc (List.replicate n .pO) ++ [true,false]) (false :: v :: r)) =
    KR 2 (b - 2*↑n - 2) [] (false :: true :: (cells (List.replicate n .pX) ++ true :: v :: r)) := by
  induction n generalizing b v r with
  | zero =>
    change runFrom M25 9 (KL 6 b [true,false] (false :: v :: r)) = _
    rw [runFrom_succ,
        step_KL_L (q := 6) (x := true) rfl,
        runFrom_succ,
        step_KL_R (q := 23) (x := false) rfl,
        runFrom_succ,
        step_KR_L (q := 24) (x := true) rfl,
        runFrom_succ,
        step_KL_L (q := 21) (x := false) rfl,
        ← KL_padL 7 _ [] _, List.nil_append,
        runFrom_succ,
        step_KL_R (q := 7) (x := false) rfl,
        runFrom_succ,
        step_KR_R (q := 23) (x := false) rfl,
        runFrom_succ,
        step_KR_R (q := 24) (x := false) rfl,
        runFrom_succ,
        step_KR_L (q := 4) (x := false) rfl,
        runFrom_succ,
        step_KL_L (q := 5) (x := true) rfl]
    rw [runFrom_zero, KL_cons, show b - 1 - 1 + 1 + 1 - 1 - 1 = b - 2 by omega]
    simp
    rw [← KR_padL 2 _ [] _]; rfl
  | succ n ih =>
    rw [show 10*(n+1)+9 = (10*n+9)+10 by omega, rc_replicate_snoc]
    obtain ⟨l, hl⟩ := prev n
    simp only [List.cons_append, fb, sb, hl]
    rw [runFrom_succ,
        step_KL_L (q := 6) (x := true) rfl,
        runFrom_succ,
        step_KL_R (q := 23) (x := false) rfl,
        runFrom_succ,
        step_KR_L (q := 24) (x := true) rfl,
        runFrom_succ,
        step_KL_L (q := 21) (x := false) rfl,
        runFrom_succ,
        step_KL_R (q := 7) (x := true) rfl,
        runFrom_succ,
        step_KR_R (q := 11) (x := false) rfl,
        runFrom_succ,
        step_KR_R (q := 3) (x := false) rfl,
        runFrom_succ,
        step_KR_L (q := 4) (x := false) rfl,
        runFrom_succ,
        step_KL_L (q := 5) (x := false) rfl,
        runFrom_succ,
        step_KL_L (q := 19) (x := true) rfl]
    rw [← hl, ih, show b - 1 - 1 + 1 + 1 - 1 - 1 - 2 * ↑n - 2 = b - 2 * ↑(n+1) - 2 by omega,
      replicate_snoc n Pr.pX, cells_append, List.append_assoc]
    rfl

theorem m25_restart (z : Nat) (h : Int) :
    runFrom M25 (12*z+42) (D25 (List.replicate z 0) h) = D25 [z+2] (h-2) ∧
    (runFrom M25 (2*z+6) (D25 (List.replicate z 0) h)).state = some qMark25 ∧
    (runFrom M25 (2*z+6) (D25 (List.replicate z 0) h)).tape
      (runFrom M25 (2*z+6) (D25 (List.replicate z 0) h)).head = symMark25 := by
  rw [before_mark]
  refine ⟨?_, rfl, ?_⟩
  · rw [show 12*z+42 = (2*z+6) + (7 + (10*(z+2)+9)) by omega,
        runFrom_add, before_mark, runFrom_add M25 7, author, drain,
        show h + 2*↑(z+2) - 2*↑(z+2) - 2 = h - 2 by omega]
    unfold D25
    rw [DSeq25_eq_KR]
    have he : encSeq25 ([0,0] ++ [z+2]) = cells (List.replicate (z+2) .pX) ++ [true,true,true,true] := by
      change cells (List.replicate (z+2) .pX ++ [.pU,.pU]) = _
      rw [cells_append]; rfl
    rw [he]
  · rw [← KR_padR 22 _ _ []]
    exact zipperTape_at_head _ _ false []

end Guard
