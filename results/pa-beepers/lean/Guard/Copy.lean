import Guard.Phases

/-!
Comparison rounds, FIFO copying, and the combinatorics of the word update.
In round_fail_setup the first smaller digit t can be any value below c.
The remaining c-1-t temporary G pairs are repaired by the leftward sweep.
Adapted from Mira-Cult, Machine26Stair/Copy.lean.
-/

set_option autoImplicit false

namespace Guard

open BeeperPA

def blocksG : List Nat → List Pr
  | []      => []
  | g :: gs => List.replicate g .pX ++ .pU :: blocksG gs

@[simp] theorem blocksG_nil : blocksG [] = [] := rfl
@[simp] theorem blocksG_cons (g : Nat) (gs : List Nat) :
    blocksG (g :: gs) = List.replicate g .pX ++ .pU :: blocksG gs := rfl

theorem blocksG_append : (G1 G2 : List Nat) →
    blocksG (G1 ++ G2) = blocksG G1 ++ blocksG G2
  | [], _       => rfl
  | g :: gs, G2 => by simp [blocksG_append gs G2, List.append_assoc]

@[simp] theorem blocksG_length : (G : List Nat) →
    (blocksG G).length = Worm.wormSize G
  | []      => rfl
  | g :: gs => by simp [blocksG_length gs, Worm.wormSize_cons]; omega

theorem AllXU_blocksG : (G : List Nat) → AllXU (blocksG G)
  | []      => trivial
  | g :: gs => AllXU_append (AllXU_replicate_pX g) ⟨.inr rfl, AllXU_blocksG gs⟩

def ValidLeft (Q_left : List Pr) (sep : Pr) : Prop :=
  (sep = .pU ∨ sep = .pO) ∧ ∃ W_xu : List Pr, AllXU W_xu ∧ Q_left ++ [sep] = [.pO] ++ W_xu

theorem round_pass {N S : Nat} (Q_left : List Pr) (sep : Pr) (hsep : sep = .pU ∨ sep = .pO)
    (p c m g : Nat) (R : List Pr) (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hc : 1 ≤ c) (hg : c ≤ g) (hmS : p + (c - 1) + m ≤ S) (hgS : g ≤ S)
    (hk : EvNoMark25 N (KR 13 (b + 2 * ↑g + 2)
      (rc (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++
           List.replicate 1 .pX ++ List.replicate (c - 1) .pG ++ List.replicate (g - c) .pX ++ [.pU]) ++ lr0)
      (cells R)) P) :
    EvNoMark25 (N + (8 * S * S + 22 * S + 16)) (KR 13 b
      (rc (Q_left ++ [sep] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate g .pX ++ .pU :: R))) P := by
  have hb_end : b + 2 * ↑(c - 1) + 2 * ↑(g - c) + 4 = b + 2 * ↑g + 2 := by omega
  have h1 := match_end Q_left sep hsep (p + (c - 1) + m) (c - 1) (g - c) R b lr0 (by
    rw [hb_end]
    simpa [List.append_assoc] using hk)
  have hrew_r : cells (List.replicate (c - 1) .pG ++ .pX :: List.replicate (g - c) .pX ++ .pU :: R) =
      cells (List.replicate (0 + (c - 1)) .pG ++ List.replicate ((g - c) + 1) .pX ++ (.pU :: R)) := by
    rw [Nat.zero_add, List.replicate_succ]
  have hrew_l : rc (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU]) ++ lr0 =
      rc ((Q_left ++ [sep] ++ List.replicate p .pX) ++ List.replicate 0 .pG ++
          List.replicate ((c - 1) + m) .pX ++ [.pU]) ++ lr0 := by
    have hpcm : p + (c - 1) + m = p + (c - 1 + m) := by omega
    rw [hpcm, ← replicate_add_eq p (c - 1 + m) Pr.pX]
    simp [List.append_assoc]
  rw [hrew_r, hrew_l] at h1
  have h2 := match_many (Q_left ++ [sep] ++ List.replicate p Pr.pX) (Pr.pU :: R) b lr0 (c - 1) 0 m 0 (g - c + 1) h1
  have hrew_in_l :
      rc ((Q_left ++ [sep] ++ List.replicate p .pX) ++ List.replicate ((c - 1) + 0) .pG ++
          List.replicate m .pX ++ [.pU]) ++ lr0 =
      rc (Q_left ++ [sep] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++
          List.replicate m .pX ++ [.pU]) ++ lr0 := by
    simp [List.append_assoc]
  have hrew_in_r :
      cells (List.replicate 0 .pG ++ List.replicate ((c - 1) + (g - c + 1)) .pX ++ (.pU :: R)) =
      cells (List.replicate g .pX ++ .pU :: R) := by
    have hg_eq : (c - 1) + (g - c + 1) = g := by omega
    rw [hg_eq]; simp
  rw [hrew_in_l, hrew_in_r] at h2
  refine ev_mono ?_ h2
  have hcS : c - 1 ≤ S := by omega
  have h4S : 4 * (0 + (c - 1)) + 4 * (c - 1 + m) + 10 ≤ 8 * S + 10 := by omega
  have hmul : (c - 1) * (4 * (0 + (c - 1)) + 4 * (c - 1 + m) + 10) ≤ S * (8 * S + 10) :=
    Nat.mul_le_mul hcS h4S
  have hdist : S * (8 * S + 10) = 8 * S * S + 10 * S := by
    rw [Nat.mul_add, ← Nat.mul_assoc S 8 S, Nat.mul_comm S 8, Nat.mul_assoc 8 S S, Nat.mul_comm S 10]
  omega

theorem rounds {N S : Nat} (c : Nat) (R : List Pr) (b_word : Int) (lr0 : List Bool)
    {P : Spec.Config → Prop} (hc : 1 ≤ c) :
    (G : List Nat) → (∀ g ∈ G, c ≤ g ∧ g ≤ S) →
    (Q_left : List Pr) → (sep : Pr) → (p m : Nat) → ValidLeft Q_left sep → p + (c - 1) + m ≤ S →
    (∀ Q'' sep'' p'' m'', ValidLeft Q'' sep'' → p'' + (c - 1) + m'' ≤ S →
      Q'' ++ [sep''] ++ List.replicate (p'' + (c - 1) + m'') .pX ++ [.pU] =
        Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++ blocksG G →
      EvNoMark25 N
        (KR 13 (b_word + 2 * ↑(Q''.length + 1 + (p'' + (c - 1) + m'') + 1))
          (rc (Q'' ++ [sep''] ++ List.replicate p'' .pX ++ List.replicate (c - 1) .pG ++
               List.replicate m'' .pX ++ [.pU]) ++ lr0)
          (cells R)) P) →
    EvNoMark25 (N + G.length * (8 * S * S + 22 * S + 16))
      (KR 13 (b_word + 2 * ↑(Q_left.length + 1 + (p + (c - 1) + m) + 1))
        (rc (Q_left ++ [sep] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++
             List.replicate m .pX ++ [.pU]) ++ lr0)
        (cells (blocksG G ++ R))) P
  | [], _, Q_left, sep, p, m, hQ, hmS, K => by
    simpa using K Q_left sep p m hQ hmS (by simp)
  | g :: gs, hG, Q_left, sep, p, m, hQ, hmS, K => by
    obtain ⟨hcg, hgS⟩ := hG g (.head gs)
    let Q_next := Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX
    let sep_next := Pr.pU
    let p_next := 1
    let m_next := g - c
    have hQ_next : ValidLeft Q_next sep_next := by
      rcases hQ with ⟨_, W_xu, hW_xu, hEq⟩
      refine ⟨.inl rfl, W_xu ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU],
        AllXU_append (AllXU_append hW_xu (AllXU_replicate_pX _)) ⟨.inr rfl, trivial⟩, ?_⟩
      dsimp [Q_next, sep_next]
      have hassoc : (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX) ++ [Pr.pU] =
          (Q_left ++ [sep]) ++ (List.replicate (p + (c - 1) + m) .pX ++ [Pr.pU]) := by
        simp [List.append_assoc]
      rw [hassoc, hEq]
      simp [List.append_assoc]
    have hm_next : p_next + (c - 1) + m_next ≤ S := by dsimp [p_next, m_next]; omega
    have ih := rounds c R b_word lr0 hc gs (fun x hx => hG x (.tail g hx))
      Q_next sep_next p_next m_next hQ_next hm_next (by
        intro Q'' sep'' p'' m'' hQ'' hm'' heq
        apply K Q'' sep'' p'' m'' hQ'' hm''
        rw [heq]
        dsimp [Q_next, sep_next, p_next, m_next]
        have hg_eq : 1 + (c - 1) + (g - c) = g := by omega
        rw [hg_eq]
        simp [List.append_assoc])
    have hb_next : b_word + 2 * ↑(Q_left.length + 1 + (p + (c - 1) + m) + 1) + 2 * ↑g + 2 =
        b_word + 2 * ↑(Q_next.length + 1 + (p_next + (c - 1) + m_next) + 1) := by
      dsimp [Q_next, sep_next, p_next, m_next]; simp; omega
    have hrc_next :
        rc (Q_next ++ [sep_next] ++ List.replicate p_next .pX ++ List.replicate (c - 1) .pG ++
            List.replicate m_next .pX ++ [.pU]) ++ lr0 =
        rc (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++
             List.replicate 1 .pX ++ List.replicate (c - 1) .pG ++ List.replicate (g - c) .pX ++ [.pU]) ++ lr0 := by
      dsimp [Q_next, sep_next, p_next, m_next]
    rw [← hb_next, hrc_next] at ih
    have hstep := round_pass (S := S) Q_left sep hQ.1 p c m g (blocksG gs ++ R)
      (b_word + 2 * ↑(Q_left.length + 1 + (p + (c - 1) + m) + 1)) lr0 hc hcg hmS hgS ih
    have hcells : cells (List.replicate g .pX ++ .pU :: (blocksG gs ++ R)) =
        cells (blocksG (g :: gs) ++ R) := by
      simp [blocksG_cons, List.append_assoc]
    rw [hcells] at hstep
    refine ev_mono ?_ hstep
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem round_fail_setup {N S : Nat} (Q'' : List Pr) (sep'' : Pr) (p'' c m'' t : Nat) (R : List Pr)
    (b_word : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (ht : t < c) (hprev : ∃ l, lr0 = true :: l) (_hc : 1 ≤ c) (_hcS : c ≤ S) (_hmS : p'' + (c - 1) + m'' ≤ S)
    (hQ : ValidLeft Q'' sep'')
    (hQ_le : Q''.length + 1 + (p'' + (c - 1) + m'') ≤ S)
    (hk : ∀ W_all : List Pr, AllXU W_all →
      [.pO] ++ W_all = Q'' ++ [sep''] ++ List.replicate (p'' + (c - 1) + m'') .pX →
      EvNoMark25 N
        (KL 5 (b_word + 2 * ↑(W_all.length + 1))
          (rc ([.pU] ++ W_all) ++ lr0)
          (cells ([.pU] ++ List.replicate t .pX ++ .pU :: R))) P) :
    EvNoMark25 (N + (8 * S * S + 20 * S + 9))
      (KR 13 (b_word + 2 * ↑(Q''.length + 1 + (p'' + (c - 1) + m'') + 1))
        (rc (Q'' ++ [sep''] ++ List.replicate p'' .pX ++ List.replicate (c - 1) .pG ++
             List.replicate m'' .pX ++ [.pU]) ++ lr0)
        (cells (List.replicate t .pX ++ .pU :: R))) P := by
  let b := b_word + 2 * ↑(Q''.length + 1 + (p'' + (c - 1) + m'') + 1)
  obtain ⟨_, W_xu, hW_xu, hQ_eq⟩ := hQ
  let W_all := W_xu ++ List.replicate (p'' + (c - 1) + m'') .pX
  have hW_all : AllXU W_all := AllXU_append hW_xu (AllXU_replicate_pX _)
  have hW_eq : [.pO] ++ W_all = Q'' ++ [sep''] ++ List.replicate (p'' + (c - 1) + m'') .pX := by
    dsimp [W_all]
    change ([.pO] ++ W_xu) ++ List.replicate (p'' + (c - 1) + m'') .pX = _
    rw [← hQ_eq, List.append_assoc]
  have hW_len : W_all.length + 1 = Q''.length + 1 + (p'' + (c - 1) + m'') := by
    have hl := congrArg List.length hW_eq
    dsimp [W_all] at hl ⊢
    simp at hl ⊢
    omega
  have hb_sub : b - 2 = b_word + 2 * ↑(W_all.length + 1) := by
    dsimp [b]
    omega

  let a := c - 1 - t
  let V := W_xu ++ List.replicate p'' .pX ++ List.replicate a .pG ++ List.replicate (t + m'') .pX
  have hv : ∀ p ∈ V, Dirt p := by
    intro p hp
    simp only [V, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · rcases mem_of_AllXU hW_xu p hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inl (List.eq_of_mem_replicate hp)
    · exact Or.inr (Or.inr (List.eq_of_mem_replicate hp))
    · exact Or.inl (List.eq_of_mem_replicate hp)
  have hm : V.map heal = W_all := by
    have hid : W_xu.map heal = W_xu := by
      conv => rhs; rw [← List.map_id W_xu]
      apply List.map_congr_left
      intro p hp
      rcases mem_of_AllXU hW_xu p hp with rfl | rfl <;> rfl
    dsimp only [V, W_all]
    simp only [List.map_append, hid, List.map_replicate, heal, List.append_assoc, replicate_add_eq]
    rw [show p'' + (a + (t + m'')) = p'' + (c - 1) + m'' by dsimp [a]; omega]
  have hfail := fail_setup W_all t R b lr0 hW_all V hv hm hprev (by
    rw [hb_sub]
    exact hk W_all hW_all hW_eq)
  have hrc_fail : rc ([.pO] ++ V ++ [.pU]) ++ lr0 =
      rc ((Q'' ++ [sep''] ++ List.replicate p'' .pX) ++
          List.replicate a .pG ++ List.replicate (t + m'') .pX ++ [.pU]) ++ lr0 := by
    dsimp only [V]
    rw [hQ_eq]
    simp [List.append_assoc]
  rw [hrc_fail] at hfail
  have hrew_r : cells (List.replicate t .pG ++ .pU :: R) =
      cells (List.replicate (0 + t) .pG ++ List.replicate 0 .pX ++ (.pU :: R)) := by simp
  rw [hrew_r] at hfail
  have h2 := match_many (Q'' ++ [sep''] ++ List.replicate p'' Pr.pX) (Pr.pU :: R) b lr0
    t a m'' 0 0 hfail
  rw [show t + a = c - 1 by dsimp [a]; omega] at h2
  simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at h2
  refine ev_mono ?_ h2
  have hcS' : t ≤ S := by omega
  have hW_le : W_all.length ≤ S := by omega
  have h4S : 4 * (0 + t) + 4 * (t + m'') + 10 ≤ 8 * S + 10 := by omega
  have hmul : t * (4 * (0 + t) + 4 * (t + m'') + 10) ≤ S * (8 * S + 10) :=
    Nat.mul_le_mul hcS' h4S
  have hdist : S * (8 * S + 10) = 8 * S * S + 10 * S := by
    rw [Nat.mul_add, ← Nat.mul_assoc S 8 S, Nat.mul_comm S 8, Nat.mul_assoc 8 S S, Nat.mul_comm S 10]
  omega

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => f (iter f n x)

theorem iter_succ_right {α : Type} (f : α → α) : (n : Nat) → (x : α) →
    iter f (n + 1) x = iter f n (f x)
  | 0, _     => rfl
  | n + 1, x => congrArg f (iter_succ_right f n x)

def cpy (k : Nat) (W : List Pr) : List Pr :=
  W.getD (k - 1) .pX :: W

theorem take_len_append {α : Type} : (U V : List α) → (U ++ V).take U.length = U
  | [], _      => rfl
  | x :: xs, V => by simp [take_len_append xs V]

theorem drop_len_append {α : Type} : (U V : List α) → (U ++ V).drop U.length = V
  | [], _      => rfl
  | _ :: xs, V => by simp [drop_len_append xs V]

theorem getD_len_append {α : Type} : (U V : List α) → (x d : α) →
    (U ++ x :: V).getD U.length d = x
  | [], _, _, _      => rfl
  | _ :: xs, V, x, d => getD_len_append xs V x d

theorem decomp1 : (n : Nat) → (W : List Pr) → n < W.length →
    ∃ A p W2, W = A ++ p :: W2 ∧ A.length = n
  | 0, p :: W2, _     => ⟨[], p, W2, rfl, rfl⟩
  | 0, [], h          => by simp at h
  | _ + 1, [], h      => by simp at h
  | n + 1, x :: ws, h => by
    obtain ⟨A, p, W2, rfl, hlen⟩ := decomp1 n ws (by simp at h; omega)
    exact ⟨x :: A, p, W2, rfl, by simp [hlen]⟩

theorem XU_getD : {W : List Pr} → AllXU W → (i : Nat) → XU (W.getD i .pX)
  | [], _, _                => .inl rfl
  | _ :: _, ⟨hp, _⟩, 0      => hp
  | _ :: _, ⟨_, hws⟩, i + 1 => XU_getD hws i

theorem AllXU_cpy (k : Nat) {W : List Pr} (hW : AllXU W) : AllXU (cpy k W) :=
  ⟨XU_getD hW (k - 1), hW⟩

theorem AllXU_iter_cpy (k : Nat) : (n : Nat) → {W : List Pr} → AllXU W →
    AllXU (iter (cpy k) n W)
  | 0, _, hW     => hW
  | n + 1, _, hW => AllXU_cpy k (AllXU_iter_cpy k n hW)

@[simp] theorem iter_cpy_length (k : Nat) : (n : Nat) → (W : List Pr) →
    (iter (cpy k) n W).length = n + W.length
  | 0, W     => by simp [iter]
  | n + 1, W => by simp [iter, cpy, iter_cpy_length k n W]; omega

theorem AllXU_take : {n : Nat} → {W : List Pr} → AllXU W → AllXU (W.take n)
  | 0, _, _          => trivial
  | _ + 1, [], _     => trivial
  | _ + 1, _ :: _, ⟨hp, hws⟩ => ⟨hp, AllXU_take hws⟩

theorem AllXU_drop : {n : Nat} → {W : List Pr} → AllXU W → AllXU (W.drop n)
  | 0, _, h          => h
  | _ + 1, [], _     => trivial
  | n + 1, _ :: _, ⟨_, hws⟩ => AllXU_drop (n := n) hws

theorem copy_paid_loop {N : Nat} (k : Nat) (hk1 : 1 ≤ k) {P : Spec.Config → Prop} :
    (rem : Nat) → (W : List Pr) → (b : Int) →
    k ≤ W.length → AllXU W →
    EvNoMark25 N (KL 5 (b - 2 * ↑rem) (rc ((iter (cpy k) rem W).take k) ++ [true,false])
      (cells ((iter (cpy k) rem W).drop k))) P →
    EvNoMark25 (N + rem * (6 * k + 6)) (KL 5 b (rc (List.replicate rem .pO ++ W.take k) ++ [true,false])
      (cells (W.drop k))) P
  | 0, W, b, _, _, hk => by simpa [iter] using hk
  | rem + 1, W, b, hlen, hW, hk => by
    obtain ⟨Pfx, p, R, rfl, hPfx_len⟩ := decomp1 (k - 1) W (by omega)
    obtain ⟨hPfx_XU, hp_XU, hR_XU⟩ := AllXU_split hW
    have hk_eq : k = (Pfx ++ [p]).length := by simp [hPfx_len]; omega
    have htake : (Pfx ++ p :: R).take k = Pfx ++ [p] := by
      have hassoc : Pfx ++ p :: R = (Pfx ++ [p]) ++ R := by simp
      rw [hassoc, hk_eq, take_len_append]
    have hdrop : (Pfx ++ p :: R).drop k = R := by
      have hassoc : Pfx ++ p :: R = (Pfx ++ [p]) ++ R := by simp
      rw [hassoc, hk_eq, drop_len_append]
    have hcpy : cpy k (Pfx ++ p :: R) = p :: Pfx ++ p :: R := by
      unfold cpy
      have hidx : k - 1 = Pfx.length := by omega
      rw [hidx, getD_len_append]
      rfl
    have htake_cpy : (cpy k (Pfx ++ p :: R)).take k = p :: Pfx := by
      rw [hcpy]
      have hk2 : k = (p :: Pfx).length := by simp [hPfx_len]; omega
      have hassoc : p :: Pfx ++ p :: R = (p :: Pfx) ++ (p :: R) := by simp
      rw [hassoc, hk2, take_len_append]
    have hdrop_cpy : (cpy k (Pfx ++ p :: R)).drop k = p :: R := by
      rw [hcpy]
      have hk2 : k = (p :: Pfx).length := by simp [hPfx_len]; omega
      have hassoc : p :: Pfx ++ p :: R = (p :: Pfx) ++ (p :: R) := by simp
      rw [hassoc, hk2, drop_len_append]
    have ih := copy_paid_loop k hk1 rem (cpy k (Pfx ++ p :: R)) (b - 2)
      (by rw [hcpy]; simp [hPfx_len]; omega)
      (AllXU_cpy k hW)
      (by
        have hb : (b - 2) - 2 * ↑rem = b - 2 * ↑(rem + 1) := by omega
        rw [hb, ← iter_succ_right]
        exact hk)
    rw [htake_cpy, hdrop_cpy] at ih
    have hstep := copy_one_paid Pfx p R rem b hPfx_XU hp_XU (by simpa using ih)
    rw [htake, hdrop]
    refine ev_mono ?_ (by simpa [List.append_assoc] using hstep)
    have hmul : (rem + 1) * (6 * k + 6) = rem * (6 * k + 6) + (6 * k + 6) := Nat.succ_mul rem _
    omega

private theorem list_snoc_cases {α : Type} : (xs : List α) →
    xs = [] ∨ ∃ ys y, xs = ys ++ [y]
  | [] => .inl rfl
  | x :: xs => by
    rcases list_snoc_cases xs with rfl | ⟨ys, y, rfl⟩
    · exact .inr ⟨[], x, rfl⟩
    · exact .inr ⟨x :: ys, y, rfl⟩

private theorem settle_loop_aux {N L : Nat} {P : Spec.Config → Prop} :
    (m : Nat) → (Pfx R : List Pr) → (b : Int) →
    Pfx.length = m → m ≤ L → AllXU Pfx →
    EvNoMark25 N (KR 2 (b - 2 * ↑Pfx.length - 2) [] (false :: true :: cells (Pfx ++ R))) P →
    EvNoMark25 (N + m * (6 * L + 8) + 1) (KL 5 b (rc Pfx ++ [true,false]) (cells R)) P
  | 0, Pfx, R, b, hm, _, _, hk => by
    have hnil : Pfx = [] := List.eq_nil_of_length_eq_zero hm
    subst hnil
    simp only [List.length_nil, Int.ofNat_zero, Int.mul_zero, Int.sub_zero, List.nil_append] at hk
    simpa using settle_done b R hk
  | m + 1, Pfx, R, b, hm, hmL, hPfx, hk => by
    rcases list_snoc_cases Pfx with rfl | ⟨Pfx', p, rfl⟩
    · simp at hm
    · obtain ⟨hPfx', hp, _⟩ := AllXU_split hPfx
      have hlen' : Pfx'.length = m := by simp at hm; omega
      have hpL : Pfx'.length ≤ L := by omega
      have ih := settle_loop_aux (N := N) (L := L) m Pfx' (p :: R) (b - 2) hlen'
        (Nat.le_trans (Nat.le_succ m) hmL) hPfx' (by
        have hb : (b - 2) - 2 * ↑Pfx'.length - 2 = b - 2 * ↑(Pfx' ++ [p]).length - 2 := by
          simp; omega
        have hcells : cells (Pfx' ++ p :: R) = cells ((Pfx' ++ [p]) ++ R) := by
          simp [List.append_assoc]
        rw [hb, hcells]
        exact hk)
      have hstep := settle_one Pfx' p R b hPfx' hp ih
      refine ev_mono ?_ hstep
      have hmul : (m + 1) * (6 * L + 8) = m * (6 * L + 8) + (6 * L + 8) := Nat.succ_mul m _
      omega

theorem settle_loop {N : Nat} (Pfx R : List Pr) (b : Int) {P : Spec.Config → Prop}
    (hPfx : AllXU Pfx)
    (hk : EvNoMark25 N (KR 2 (b - 2 * ↑Pfx.length - 2) [] (false :: true :: cells (Pfx ++ R))) P) :
    EvNoMark25 (N + Pfx.length * (6 * Pfx.length + 8) + 1) (KL 5 b (rc Pfx ++ [true,false]) (cells R)) P :=
  settle_loop_aux Pfx.length Pfx R b rfl (Nat.le_refl _) hPfx hk

def seqRange : Nat → Nat → List Nat
  | _, 0     => []
  | s, m + 1 => s :: seqRange (s + 1) m

@[simp] theorem seqRange_zero (s : Nat) : seqRange s 0 = [] := rfl
@[simp] theorem seqRange_succ (s m : Nat) : seqRange s (m + 1) = s :: seqRange (s + 1) m := rfl

@[simp] theorem seqRange_length : (s m : Nat) → (seqRange s m).length = m
  | _, 0     => rfl
  | s, m + 1 => by simp [seqRange_length (s + 1) m]

theorem seqRange_append : (s m1 m2 : Nat) →
    seqRange s (m1 + m2) = seqRange s m1 ++ seqRange (s + m1) m2
  | s, 0, _     => by simp
  | s, m1 + 1, m2 => by
    have hadd : (s + 1) + m1 = s + (m1 + 1) := by omega
    have hlen : m1 + 1 + m2 = (m1 + m2) + 1 := by omega
    rw [hlen, seqRange_succ, seqRange_succ, List.cons_append, seqRange_append (s + 1) m1 m2, hadd]

theorem seqRange_snoc (s m : Nat) :
    seqRange s (m + 1) = seqRange s m ++ [s + m] :=
  seqRange_append s m 1

theorem take_seqRange : {m N : Nat} → m ≤ N → (s : Nat) →
    (seqRange s N).take m = seqRange s m
  | 0, _, _, _ => by simp
  | _ + 1, 0, hle, _ => nomatch hle
  | m + 1, N + 1, hle, s => by
    simp only [seqRange_succ, List.take_succ_cons]
    exact congrArg (s :: ·) (take_seqRange (Nat.le_of_succ_le_succ hle) (s + 1))

theorem take_map_eq {α β : Type} (f : α → β) : (m : Nat) → (L : List α) →
    (L.map f).take m = (L.take m).map f
  | 0, _           => rfl
  | _ + 1, []      => rfl
  | m + 1, _ :: xs => by
    simp only [List.map_cons, List.take_succ_cons, take_map_eq f m xs]

theorem getD_map_seqRange {α : Type} (f : Nat → α) (d : α) :
    (s : Nat) → {i N : Nat} → i < N →
    ((seqRange s N).map f).getD i d = f (s + i)
  | _, _, 0, hi => nomatch hi
  | s, 0, _ + 1, _ => by simp
  | s, i + 1, N + 1, hi => by
    simp only [seqRange_succ, List.map_cons, List.getD_cons_succ]
    rw [getD_map_seqRange f d (s + 1) (Nat.lt_of_succ_lt_succ hi)]
    congr 1
    omega

theorem seqRange_map_shift {α : Type} (f : Nat → α) : (s m : Nat) →
    (seqRange (s + 1) m).map f = (seqRange s m).map (fun j => f (j + 1))
  | _, 0     => rfl
  | s, m + 1 => by
    simp only [seqRange_succ, List.map_cons]
    exact congrArg (f (s + 1) :: ·) (seqRange_map_shift f (s + 1) m)

theorem map_getD_seqRange_full {α : Type} (d : α) : (w : List α) →
    (seqRange 0 w.length).map (fun j => w.getD j d) = w
  | []      => rfl
  | a :: ws => by
    simp only [List.length_cons, seqRange_succ, List.map_cons]
    have h0 : (a :: ws).getD 0 d = a := rfl
    rw [h0, seqRange_map_shift]
    exact congrArg (a :: ·) (map_getD_seqRange_full d ws)

theorem mem_seqRange {j s m : Nat} : j ∈ seqRange s m → s ≤ j ∧ j < s + m := by
  induction m generalizing s with
  | zero => intro h; nomatch h
  | succ m ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | htl
    · omega
    · have := ih htl
      omega

theorem map_congr_mem {α β : Type} {f g : α → β} : {L : List α} →
    (∀ x ∈ L, f x = g x) → L.map f = L.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x (.head xs), map_congr_mem (fun y hy => h y (.tail x hy))]

def cyc {α : Type} (d : α) (w : List α) (j : Nat) : α :=
  w.getD (j % w.length) d

theorem cyc_period {α : Type} (d : α) (w : List α) (j : Nat) :
    cyc d w (w.length + j) = cyc d w j := by
  unfold cyc
  rw [Nat.add_comm w.length j, Nat.add_mod_right]

theorem map_cyc_seqRange0 {α : Type} (d : α) (w : List α) :
    (seqRange 0 w.length).map (cyc d w) = w := by
  rw [map_congr_mem (g := fun j => w.getD j d)]
  · exact map_getD_seqRange_full d w
  · intro j hj
    obtain ⟨_, hlt⟩ := mem_seqRange hj
    unfold cyc
    rw [Nat.mod_eq_of_lt (by omega)]

theorem map_cyc_shift {α : Type} (d : α) (w : List α) : (m s : Nat) →
    (seqRange (w.length + s) m).map (cyc d w) = (seqRange s m).map (cyc d w)
  | 0, _ => rfl
  | m + 1, s => by
    simp only [seqRange_succ, List.map_cons, cyc_period]
    have hadd : w.length + s + 1 = w.length + (s + 1) := by omega
    rw [hadd, map_cyc_shift d w m (s + 1)]

theorem map_cyc_split {α : Type} (d : α) (w : List α) (m : Nat) :
    (seqRange 0 (w.length + m)).map (cyc d w) = w ++ (seqRange 0 m).map (cyc d w) := by
  rw [seqRange_append 0 w.length m, List.map_append, map_cyc_seqRange0]
  congr 1
  have h0 : 0 + w.length = w.length + 0 := by omega
  rw [h0, map_cyc_shift]

def repeatBlocks {α : Type} (w : List α) : Nat → List α
  | 0     => []
  | M + 1 => w ++ repeatBlocks w M

theorem repeatBlocks_eq_cyc {α : Type} (d : α) (w : List α) : (M : Nat) →
    repeatBlocks w M = (seqRange 0 (M * w.length)).map (cyc d w)
  | 0 => by simp [repeatBlocks]
  | M + 1 => by
    have hmul : (M + 1) * w.length = w.length + M * w.length := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [repeatBlocks, hmul, map_cyc_split, repeatBlocks_eq_cyc d w M]

def blk (a : Nat) : List Pr := Pr.pU :: List.replicate a Pr.pX

def bl : List Nat → List Pr
  | []      => []
  | a :: as => blk a ++ bl as

@[simp] theorem bl_nil : bl [] = [] := rfl
@[simp] theorem bl_cons (a : Nat) (as : List Nat) : bl (a :: as) = blk a ++ bl as := rfl

theorem bl_singleton (a : Nat) : bl [a] = blk a := by
  simp [bl]

theorem bl_append : (L1 L2 : List Nat) → bl (L1 ++ L2) = bl L1 ++ bl L2
  | [], _       => rfl
  | a :: as, L2 => by simp [bl_append as L2, List.append_assoc]

theorem bl_repeatBlocks (B : List Nat) : (M : Nat) →
    bl (repeatBlocks B M) = repeatBlocks (bl B) M
  | 0     => rfl
  | M + 1 => by simp [repeatBlocks, bl_append, bl_repeatBlocks B M]

theorem rev_blocksG : (L : List Nat) → (blocksG L).reverse = bl L.reverse
  | [] => rfl
  | a :: as => by
    simp only [blocksG_cons, List.reverse_cons, bl_append, bl_singleton]
    rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, rev_blocksG as]
    unfold blk
    simp [List.append_assoc]

theorem take_replicate_append {α : Type} (x : α) : {m n : Nat} → m ≤ n → (X : List α) →
    (List.replicate n x ++ X).take m = List.replicate m x
  | 0, _, _, _ => by simp
  | _ + 1, 0, hle, _ => nomatch hle
  | m + 1, n + 1, hle, X => by
    simp only [List.replicate_succ, List.cons_append, List.take_succ_cons]
    exact congrArg (x :: ·) (take_replicate_append x (Nat.le_of_succ_le_succ hle) X)

theorem take_append_of_ge {α : Type} : (U V : List α) → {k : Nat} → U.length ≤ k →
    (U ++ V).take k = U ++ V.take (k - U.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, hle => nomatch hle
  | u :: us, V, k + 1, hle => by
    simp only [List.cons_append, List.take_succ_cons, List.length_cons]
    have hsub : k + 1 - (us.length + 1) = k - us.length := by omega
    rw [hsub, take_append_of_ge us V (Nat.le_of_succ_le_succ hle)]

theorem truncStream_bl_spec (e : Nat → Nat) :
    (j m N : Nat) → m < N →
    bl (Worm.truncStream e j m) = (bl ((seqRange j N).map e)).take (m + 1) := by
  intro j m N hmN
  cases N with
  | zero => nomatch hmN
  | succ N' =>
    rw [Worm.truncStream]
    simp only [seqRange_succ, List.map_cons, bl_cons]
    by_cases hle : m ≤ e j
    · rw [if_pos hle, bl_singleton]
      unfold blk
      simp only [List.cons_append, List.take_succ_cons]
      rw [take_replicate_append Pr.pX hle]
    · rw [if_neg hle, bl_cons]
      have hm_lt : m - (e j + 1) < m := by omega
      have hN'_lt : m - (e j + 1) < N' := by omega
      rw [truncStream_bl_spec e (j + 1) (m - (e j + 1)) N' hN'_lt]
      have hblk_len : (blk (e j)).length = e j + 1 := by unfold blk; simp
      have hge : (blk (e j)).length ≤ m + 1 := by rw [hblk_len]; omega
      rw [take_append_of_ge (blk (e j)) _ hge, hblk_len]
      have hsub : (m + 1) - (e j + 1) = m - (e j + 1) + 1 := by omega
      rw [hsub]
termination_by _ m _ _ => m

theorem getD_append_left_gen {α : Type} (d : α) : (U V : List α) → {i : Nat} → i < U.length →
    (U ++ V).getD i d = U.getD i d
  | [], _, _, hi => nomatch hi
  | _ :: _, _, 0, _ => rfl
  | _ :: us, V, _ + 1, hi => getD_append_left_gen d us V (Nat.lt_of_succ_lt_succ hi)

theorem getD_reverse_eq {α : Type} (d : α) : (L : List α) → {i : Nat} → i < L.length →
    L.reverse.getD i d = L.getD (L.length - 1 - i) d
  | [], _, hi => nomatch hi
  | x :: xs, i, hi => by
    rw [List.reverse_cons]
    simp only [List.length_cons] at hi ⊢
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · have hlt_rev : i < xs.reverse.length := by simpa using hlt
      rw [getD_append_left_gen d xs.reverse [x] hlt_rev, getD_reverse_eq d xs hlt]
      have hidx : xs.length + 1 - 1 - i = (xs.length - 1 - i) + 1 := by omega
      rw [hidx, List.getD_cons_succ]
    · have heq : i = xs.length := by omega
      subst heq
      have hl : xs.length = xs.reverse.length := by simp
      have h0 : xs.length + 1 - 1 - xs.length = 0 := by omega
      rw [h0]
      conv => lhs; arg 2; rw [hl]
      rw [getD_len_append xs.reverse [] x d]
      rfl

theorem append_cancel_left {α : Type} : (U V1 V2 : List α) → U ++ V1 = U ++ V2 → V1 = V2
  | [], _, _, h => h
  | _ :: us, V1, V2, h => by
    injection h with _ htl
    exact append_cancel_left us V1 V2 htl

theorem reverse_inj {α : Type} {L1 L2 : List α} (h : L1.reverse = L2.reverse) : L1 = L2 := by
  rw [← List.reverse_reverse L1, ← List.reverse_reverse L2, h]

theorem copy_rev (beta rest : List Pr) (hb : beta ≠ [])
    (hl : beta.reverse.getD 0 Pr.pX = Pr.pU) :
    (j : Nat) →
    ∃ C : List Pr,
      iter (cpy beta.length) j ([Pr.pU] ++ beta ++ rest) = C ++ beta ++ rest ∧
      (C ++ beta).reverse = (seqRange 0 (beta.length + (j + 1))).map (cyc Pr.pX beta.reverse)
  | 0 => by
    refine ⟨[Pr.pU], rfl, ?_⟩
    have hlen_rev : beta.length = beta.reverse.length := by simp
    conv => rhs; rw [hlen_rev, map_cyc_split Pr.pX beta.reverse 1]
    simp only [List.singleton_append, List.reverse_cons, seqRange_succ, seqRange_zero, List.map_cons, List.map_nil]
    congr 1
    unfold cyc
    have hpos : 0 < beta.reverse.length := by
      cases beta with | nil => exact absurd rfl hb | cons _ _ => simp
    rw [Nat.zero_mod, hl]
  | j + 1 => by
    obtain ⟨C, hE1, hE2⟩ := copy_rev beta rest hb hl j
    have hCB_len : (C ++ beta).length = beta.length + (j + 1) := by
      have hrev_len := congrArg List.length hE2
      simp at hrev_len ⊢
      omega
    have hb1 : 1 ≤ beta.length := by
      cases beta with | nil => exact absurd rfl hb | cons _ _ => simp
    let x := (C ++ beta).getD (beta.length - 1) Pr.pX
    refine ⟨x :: C, ?_, ?_⟩
    · change cpy beta.length (iter (cpy beta.length) j ([Pr.pU] ++ beta ++ rest)) =
        (x :: C) ++ beta ++ rest
      rw [hE1]
      unfold cpy
      have hassoc : C ++ beta ++ rest = (C ++ beta) ++ rest := by simp [List.append_assoc]
      rw [hassoc, getD_append_left_gen Pr.pX (C ++ beta) rest (by omega)]
      rfl
    · simp only [List.cons_append, List.reverse_cons]
      have hsnoc : beta.length + (j + 1 + 1) = (beta.length + (j + 1)) + 1 := by omega
      rw [hsnoc, seqRange_snoc, List.map_append, ← hE2]
      simp only [List.map_cons, List.map_nil, Nat.zero_add]
      congr 2
      have hx_rev : (C ++ beta).reverse.getD (j + 1) Pr.pX = x := by
        rw [getD_reverse_eq Pr.pX (C ++ beta) (by omega)]
        dsimp [x]
        congr 1
        omega
      rw [← hx_rev, hE2, getD_map_seqRange _ Pr.pX 0 (by omega), Nat.zero_add]
      have hlen_rev : beta.length = beta.reverse.length := by simp
      rw [hlen_rev, cyc_period]

theorem pw_append_blocksG : (L T : List Nat) → T ≠ [] →
    pw (L ++ T) = blocksG L ++ pw T
  | [], _, _ => rfl
  | a :: as, T, hT => by
    have hne : as ++ T ≠ [] := fun h => hT (List.append_eq_nil_iff.mp h).2
    rw [List.cons_append, pw_cons_ne a hne, pw_append_blocksG as T hT, blocksG_cons]
    simp [List.append_assoc]

theorem reverse_stripped_eq : {Y : Worm.Worm} → Y ≠ [] →
    ∃ T : List Nat, Y.reverse = Worm.lastVal Y :: T
  | [], hne => absurd rfl hne
  | [x], _ => ⟨[], rfl⟩
  | x :: y :: ys, _ => by
    obtain ⟨T, hT⟩ := reverse_stripped_eq (Y := y :: ys) (fun h => nomatch h)
    refine ⟨T ++ [x], ?_⟩
    have hlast : Worm.lastVal (x :: y :: ys) = Worm.lastVal (y :: ys) := rfl
    rw [hlast, List.reverse_cons, hT, List.cons_append]

theorem first_lt (c : Nat) : (L : List Nat) → (∃ x ∈ L, x < c) →
    ∃ G t H0, L = G ++ t :: H0 ∧ (∀ g ∈ G, c ≤ g) ∧ t < c
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | a :: as, hex => by
    rcases Nat.lt_or_ge a c with ha | ha
    · exact ⟨[], a, as, rfl, (fun _ h => nomatch h), ha⟩
    · rcases hex with ⟨x, hx_mem, hxc⟩
      rcases List.mem_cons.mp hx_mem with rfl | htl
      · omega
      · obtain ⟨G, t, H0, rfl, hG, ht⟩ := first_lt c as ⟨x, htl, hxc⟩
        refine ⟨a :: G, t, H0, rfl, ?_, ht⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hgtl
        · exact ha
        · exact hG g hgtl

theorem rScan_ge (c : Nat) : (idx best : Nat) → (W : Worm.Worm) →
    (∀ x ∈ W, c ≤ x) → Worm.rScan c idx best W = best
  | _, best, [], _ => rfl
  | idx, best, w :: ws, hge => by
    have hnot : ¬ (w < c) := by have := hge w (.head ws); omega
    simp only [Worm.rScan, if_neg hnot]
    exact rScan_ge c (idx + 1) best ws (fun x hx => hge x (.tail w hx))

theorem r_decomp_eq (U V : List Nat) (t c : Nat) (ht : t < c) (hV : ∀ x ∈ V, c ≤ x) :
    Worm.r (U ++ [t] ++ V ++ [c]) = U.length + 1 := by
  have hlast : Worm.lastVal (U ++ [t] ++ V ++ [c]) = c := by
    have hassoc : U ++ [t] ++ V ++ [c] = (U ++ [t] ++ V) ++ [c] := rfl
    rw [hassoc, Worm.lastVal_append_nonempty _ [c] (by simp)]
    rfl
  unfold Worm.r
  rw [hlast]
  have hsplit : U ++ [t] ++ V ++ [c] = U ++ ([t] ++ (V ++ [c])) := by simp [List.append_assoc]
  rw [hsplit, Worm.rScan_append c 1 0 U ([t] ++ (V ++ [c]))]
  simp only [List.singleton_append, Worm.rScan, if_pos ht]
  rw [rScan_ge c (1 + U.length + 1) (1 + U.length) (V ++ [c])]
  · omega
  · intro x hx
    rcases List.mem_append.mp hx with hv | hc_mem
    · exact hV x hv
    · rcases List.mem_singleton.mp hc_mem with rfl
      exact Nat.le_refl _

theorem wormSize_reverse : (X : Worm.Worm) → Worm.wormSize X.reverse = Worm.wormSize X
  | []      => rfl
  | x :: xs => by
    rw [List.reverse_cons, Worm.wormSize_append, wormSize_reverse xs,
        Worm.wormSize_singleton, Worm.wormSize_cons]
    omega

end Guard
