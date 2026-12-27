import Guard.Copy

/-!
Full positive dispatch for an arbitrary nonempty word with positive last
digit followed by z zeros. The output is cand Y (z+1). There is no marked
transition before arrival. No condition on neighbouring digits is used.
Adapted from Mira-Cult, Machine26Stair/Copy.lean.
-/

set_option autoImplicit false
namespace Guard
open BeeperPA

def C_pos25 : Nat := 50

private theorem mem_le_wormSize_sub_one : (G : List Nat) → ∀ g ∈ G, g + 1 ≤ Worm.wormSize G
  | [], _, hg => nomatch hg
  | x :: xs, g, hg => by
    simp only [Worm.wormSize_cons]
    rcases List.mem_cons.mp hg with rfl | htl
    · omega
    · have := mem_le_wormSize_sub_one xs g htl
      omega

theorem m25_positive (Y : Worm.Worm) (z : Nat) (h : Int)
    (hY : Worm.isStripped Y = true) :
    ∃ dt : Nat,
      1 ≤ dt ∧
      dt ≤ C_pos25 * (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3 ∧
      runFrom M25 dt (D25 (Y ++ List.replicate z 0) h) =
        D25 (Worm.cand Y (z + 1)) (h - 2) ∧
      ∀ i : Nat, i < dt →
        ¬ ((runFrom M25 i (D25 (Y ++ List.replicate z 0) h)).state = some qMark25 ∧
           (runFrom M25 i (D25 (Y ++ List.replicate z 0) h)).tape
             (runFrom M25 i (D25 (Y ++ List.replicate z 0) h)).head = symMark25) := by
  obtain ⟨hYne, hc1⟩ := Worm.isStripped_iff.mp hY
  let c := Worm.lastVal Y
  have hc_ge1 : 1 ≤ c := hc1
  obtain ⟨T, hYrev⟩ := reverse_stripped_eq hYne
  obtain ⟨G, t, H0, hT0, hG, ht⟩ := first_lt c (T ++ [0]) ⟨0, by simp, by omega⟩
  let H := H0 ++ [0]
  have hHne : H ≠ [] := by simp [H]
  have hT0A : T ++ [0, 0] = G ++ t :: H := by
    have h00 : T ++ [0, 0] = (T ++ [0]) ++ [0] := by simp [List.append_assoc]
    rw [h00, hT0]
    dsimp [H]
    simp [List.append_assoc]

  have hRevIn : ([0, 0] ++ Y ++ List.replicate z 0).reverse =
      List.replicate z 0 ++ (c :: (G ++ t :: H)) := by
    rw [List.reverse_append, List.reverse_append, List.reverse_replicate, hYrev]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have h00 : [0, 0] = ([] : List Nat) ++ [0, 0] := rfl
    change List.replicate z 0 ++ (c :: (T ++ [0, 0])) = List.replicate z 0 ++ (c :: (G ++ t :: H))
    rw [hT0A]
  have hEncIn : encSeq25 ([0, 0] ++ Y ++ List.replicate z 0) =
      cells (List.replicate z .pU ++ List.replicate c .pX ++
        .pU :: (blocksG G ++ (List.replicate t .pX ++ .pU :: pw H))) := by
    unfold encSeq25
    rw [hRevIn, pw_replicate_zero_append z (by simp)]
    rw [pw_cons_ne c (by cases G <;> simp)]
    rw [pw_append_blocksG G (t :: H) (by simp)]
    rw [pw_cons_ne t hHne]
    simp [List.append_assoc]

  have hS0_rev : ([0, 0] ++ Y).reverse = c :: (G ++ t :: H) := by
    rw [List.reverse_append, hYrev]
    change c :: (T ++ [0, 0]) = c :: (G ++ t :: H)
    rw [hT0A]
  have hS0_eq : [0, 0] ++ Y = H.reverse ++ [t] ++ G.reverse ++ [c] := by
    have hr := congrArg List.reverse hS0_rev
    rw [List.reverse_reverse] at hr
    rw [hr]
    simp [List.reverse_append, List.append_assoc]
  have hGrev : ∀ x ∈ G.reverse, c ≤ x := fun x hx => hG x (List.mem_reverse.mp hx)
  have hPredS0 : Worm.wormPred ([0, 0] ++ Y) = H.reverse ++ [t] ++ G.reverse ++ [c - 1] := by
    rw [hS0_eq]
    have hassoc : H.reverse ++ [t] ++ G.reverse ++ [c] = (H.reverse ++ [t] ++ G.reverse) ++ [c] := rfl
    rw [hassoc, Worm.wormPred_append_nonempty _ [c] (by simp), Worm.wormPred_singleton]
  have hrS0 : Worm.r ([0, 0] ++ Y) = H.length + 1 := by
    rw [hS0_eq, r_decomp_eq H.reverse G.reverse t c ht hGrev, List.length_reverse]
  have hBS0 : Worm.B ([0, 0] ++ Y) = G.reverse ++ [c - 1] := by
    unfold Worm.B
    rw [hPredS0, hrS0]
    have hlen_ht : (H.reverse ++ [t]).length = H.length + 1 := by simp
    have hassoc : H.reverse ++ [t] ++ G.reverse ++ [c - 1] =
        (H.reverse ++ [t]) ++ (G.reverse ++ [c - 1]) := by simp [List.append_assoc]
    rw [hassoc, ← hlen_ht, drop_len_append]
  have hBY : Worm.B Y = G.reverse ++ [c - 1] := by
    have hint := Worm.B_prefix_intact [0] hY
    change Worm.B ([0, 0] ++ Y) = Worm.B Y at hint
    rw [← hint, hBS0]
  let B0 := G.reverse ++ [c - 1]
  let Lout := Worm.truncStream (Worm.periodic B0) 0 (z + 1)
  have hCandS0 : [0, 0] ++ Worm.cand Y (z + 1) =
      (H.reverse ++ [t] ++ G.reverse ++ [c - 1]) ++ Lout := by
    have hint := (Worm.cand_prefix_intact [0] hY (z + 1)).symm
    change [0, 0] ++ Worm.cand Y (z + 1) = Worm.cand ([0, 0] ++ Y) (z + 1) at hint
    rw [hint]
    unfold Worm.cand
    rw [hPredS0, hBS0]
  let beta : List Pr := List.replicate (c - 1) Pr.pX ++ [Pr.pU] ++ blocksG G
  let rest : List Pr := List.replicate t Pr.pX ++ Pr.pU :: pw H
  have hbeta_eq : beta = blocksG ((c - 1) :: G) := by
    dsimp [beta]; simp [List.append_assoc]
  have hbeta_ne : beta ≠ [] := by
    dsimp [beta]
    cases c - 1 <;> simp
  have hbeta_rev : beta.reverse = bl B0 := by
    rw [hbeta_eq, rev_blocksG]
    dsimp [B0]
    simp
  have hbeta_head : beta.reverse.getD 0 Pr.pX = Pr.pU := by
    rw [hbeta_rev]
    dsimp [B0]
    cases G.reverse with
    | nil => rfl
    | cons _ _ => rfl
  obtain ⟨C, hCopy1, hCopy2⟩ := copy_rev beta rest hbeta_ne hbeta_head (z + 1)
  have hCrev : C.reverse = (seqRange 0 (z + 2)).map (cyc Pr.pX beta.reverse) := by
    rw [List.reverse_append] at hCopy2
    have hlen_rev : beta.length = beta.reverse.length := by simp
    rw [hlen_rev, map_cyc_split Pr.pX beta.reverse (z + 2)] at hCopy2
    exact append_cancel_left beta.reverse C.reverse _ hCopy2
  have hB0_len : 1 ≤ B0.length := by dsimp [B0]; simp
  have hbeta_len1 : 1 ≤ beta.reverse.length := by
    cases h : beta.reverse with
    | nil =>
      have := congrArg List.reverse h
      simp at this
      exact absurd this hbeta_ne
    | cons _ _ => simp
  have hbl_Lout : bl Lout = C.reverse := by
    dsimp [Lout]
    have hltN : z + 1 < (z + 2) * B0.length := by
      have hm := Nat.mul_le_mul_left (z + 2) hB0_len
      omega
    rw [truncStream_bl_spec (Worm.periodic B0) 0 (z + 1) ((z + 2) * B0.length) hltN]
    have hper : Worm.periodic B0 = cyc 0 B0 := rfl
    rw [hper, ← repeatBlocks_eq_cyc 0 B0 (z + 2), bl_repeatBlocks, ← hbeta_rev]
    rw [repeatBlocks_eq_cyc Pr.pX beta.reverse (z + 2)]
    rw [take_map_eq, take_seqRange]
    · exact hCrev.symm
    · have hm := Nat.mul_le_mul_left (z + 2) hbeta_len1
      omega
  have hC_blocks : C = blocksG Lout.reverse := by
    apply reverse_inj
    rw [rev_blocksG, List.reverse_reverse, hbl_Lout]
  have hEncOut : encSeq25 ([0, 0] ++ Worm.cand Y (z + 1)) =
      cells (iter (cpy beta.length) (z + 1) ([.pU] ++ beta ++ rest)) := by
    unfold encSeq25
    rw [hCandS0]
    have hrev_out : ((H.reverse ++ [t] ++ G.reverse ++ [c - 1]) ++ Lout).reverse =
        Lout.reverse ++ ((c - 1) :: (G ++ (t :: H))) := by
      simp [List.reverse_append, List.append_assoc]
    rw [hrev_out]
    rw [pw_append_blocksG Lout.reverse _ (by simp)]
    rw [pw_cons_ne (c - 1) (by cases G <;> simp)]
    rw [pw_append_blocksG G (t :: H) (by simp)]
    rw [pw_cons_ne t hHne]
    rw [hCopy1, hC_blocks]
    dsimp [beta, rest]
    simp [List.append_assoc]

  let N_sz := Worm.wormSize (Y ++ List.replicate z 0) + 2
  have hN_bound : c + 1 + Worm.wormSize G + z + 1 ≤ N_sz := by
    have hszY : Worm.wormSize Y = (c + 1) + Worm.wormSize T := by
      rw [← wormSize_reverse Y, hYrev, Worm.wormSize_cons]
    have hszT0 : Worm.wormSize T + 2 = Worm.wormSize G + (t + 1) + Worm.wormSize H := by
      have h1 : Worm.wormSize (T ++ [0, 0]) = Worm.wormSize T + 2 := by
        rw [Worm.wormSize_append]; simp [Worm.wormSize_cons]
      rw [← h1, hT0A, Worm.wormSize_append, Worm.wormSize_cons]
      omega
    have hszYZ : Worm.wormSize (Y ++ List.replicate z 0) = Worm.wormSize Y + z := by
      rw [Worm.wormSize_append, Worm.wormSize_replicate_zero]
    dsimp [N_sz]
    omega
  have hN5 : 2 ≤ N_sz := by omega
  let k := beta.length
  have hk_val : k = c + Worm.wormSize G := by dsimp [k, beta]; simp; omega
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ N_sz := by omega
  have hcN : c ≤ N_sz := by omega
  have hG_bound : ∀ g ∈ G, c ≤ g ∧ g ≤ N_sz := by
    intro g hg_mem
    refine ⟨hG g hg_mem, ?_⟩
    have hmem_le := mem_le_wormSize_sub_one G g hg_mem
    omega

  let b_word : Int := h + 2 * ↑(z + 1)
  let target := D25 (Worm.cand Y (z + 1)) (h - 2)
  have hEv : EvNoMark25 (50 * N_sz ^ 3) (D25 (Y ++ List.replicate z 0) h) (· = target) := by
    unfold D25
    rw [DSeq25_eq_KR, ← List.append_assoc [0, 0] Y _, hEncIn]
    have hcells_split :
        cells (List.replicate z .pU ++ List.replicate c .pX ++
          .pU :: (blocksG G ++ (List.replicate t .pX ++ .pU :: pw H))) =
        cells (List.replicate z .pU) ++
          cells (List.replicate ((c - 1) + 1) .pX ++ .pU :: (blocksG G ++ rest)) := by
      have hc_eq : c = (c - 1) + 1 := by omega
      conv => lhs; rw [hc_eq]
      dsimp [rest]
      simp [cells_append, List.append_assoc]
    rw [hcells_split]
    have hRounds := rounds (N := (12 * N_sz * N_sz + 14 * N_sz + 1) + (8 * N_sz * N_sz + 20 * N_sz + 9))
      (S := N_sz)
      c rest b_word (rc (List.replicate (z + 1) .pO) ++ [true,false]) hc_ge1 G hG_bound
      [] .pO 0 0 ⟨.inr rfl, [], trivial, rfl⟩ (by omega) (by
        intro Q'' sep'' p'' m'' hQ'' hm'' heq
        have hQ_len : Q''.length + 1 + (p'' + (c - 1) + m'') = k := by
          have hl := congrArg List.length heq
          dsimp [k, beta]
          simp at hl ⊢
          omega
        dsimp [rest]
        refine round_fail_setup (N := 12 * N_sz * N_sz + 14 * N_sz + 1) Q'' sep'' p'' c m'' t (pw H) b_word
          (rc (List.replicate (z + 1) .pO) ++ [true,false]) ht (prev _) hc_ge1 hcN hm'' hQ'' (by rw [hQ_len]; exact hkN) (by
            intro W_all hW_all hW_eq
            have hW_beta : W_all ++ [.pU] = beta := by
              have hfull : [.pO] ++ (W_all ++ [.pU]) = [.pO] ++ beta := by
                have hassoc : [.pO] ++ (W_all ++ [.pU]) = ([.pO] ++ W_all) ++ [.pU] := by
                  simp
                rw [hassoc, hW_eq]
                dsimp [beta]
                simpa [List.append_assoc] using heq
              exact append_cancel_left [.pO] _ _ hfull
            let W0 := ([.pU] ++ W_all) ++ ([.pU] ++ rest)
            have hW0_eq : W0 = [.pU] ++ beta ++ rest := by
              dsimp [W0]
              rw [← hW_beta]
              simp [List.append_assoc]
            have hrest_XU : AllXU rest :=
              AllXU_append (AllXU_replicate_pX _) ⟨.inr rfl, AllXU_pw H⟩
            have hW0_XU : AllXU W0 :=
              AllXU_append (AllXU_append ⟨.inr rfl, trivial⟩ hW_all) ⟨.inr rfl, hrest_XU⟩
            have hW_len1 : W_all.length + 1 = k := by
              have := congrArg List.length hW_beta
              dsimp [k]; simp at this ⊢; omega
            have hk_W0 : k ≤ W0.length := by
              dsimp [W0]; simp; omega
            let W_fin := iter (cpy k) (z + 1) W0
            have hW_fin_XU : AllXU W_fin := AllXU_iter_cpy k (z + 1) hW0_XU
            have hW_fin_len : W_fin.length = (z + 1) + W0.length := iter_cpy_length k (z + 1) W0
            have hk_fin : k ≤ W_fin.length := by omega
            have hPfx_len : (W_fin.take k).length = k := List.length_take_of_le hk_fin
            have hPfx_XU : AllXU (W_fin.take k) := AllXU_take hW_fin_XU
            have hSettle : EvNoMark25 (0 + (W_fin.take k).length * (6 * (W_fin.take k).length + 8) + 1)
                (KL 5 (h + 2 * ↑k) (rc (W_fin.take k) ++ [true,false]) (cells (W_fin.drop k))) (· = target) :=
              settle_loop (W_fin.take k) (W_fin.drop k) (h + 2 * ↑k) hPfx_XU (by
                apply ev_done
                rw [hPfx_len, List.take_append_drop]
                have hb_fin : (h + 2 * ↑k) - 2 * ↑k - 2 = h - 2 := by omega
                rw [hb_fin]
                dsimp [target, D25]
                have hEncOut' : encSeq25 (0 :: 0 :: Worm.cand Y (z + 1)) =
                    cells (iter (cpy beta.length) (z + 1) ([.pU] ++ beta ++ rest)) := hEncOut
                rw [DSeq25_eq_KR, hEncOut', ← hW0_eq])
            have hCopy := copy_paid_loop k hk1 (z + 1) W0 (b_word + 2 * ↑(W_all.length + 1))
              hk_W0 hW0_XU (by
                have hb_copy : b_word + 2 * ↑(W_all.length + 1) - 2 * ↑(z + 1) = h + 2 * ↑k := by
                  dsimp [b_word]; omega
                rw [hb_copy]
                exact hSettle)
            have hW0_split : W0 = (Pr.pU :: W_all) ++ (Pr.pU :: rest) := by
              dsimp [W0]
            have hW0_pfx_len : (Pr.pU :: W_all).length = k := by simp; omega
            have htake_W0 : W0.take k = [.pU] ++ W_all := by
              rw [hW0_split, ← hW0_pfx_len, take_len_append]; rfl
            have hdrop_W0 : W0.drop k = [.pU] ++ rest := by
              rw [hW0_split, ← hW0_pfx_len, drop_len_append]; rfl
            rw [htake_W0, hdrop_W0] at hCopy
            have hrc_copy : rc (List.replicate (z + 1) .pO ++ ([.pU] ++ W_all)) =
                rc ([.pU] ++ W_all) ++ rc (List.replicate (z + 1) .pO) :=
              rc_append _ _
            rw [hrc_copy, List.append_assoc] at hCopy
            have hcells_copy : cells ([.pU] ++ rest) =
                cells ([.pU] ++ List.replicate t .pX ++ .pU :: pw H) := by
              dsimp [rest]
            rw [hcells_copy] at hCopy
            refine ev_mono ?_ hCopy
            rw [hPfx_len]
            have hc1 : (z + 1) * (6 * k + 6) ≤ N_sz * (6 * N_sz + 6) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hc2 : k * (6 * k + 8) ≤ N_sz * (6 * N_sz + 8) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hd1 : N_sz * (6 * N_sz + 6) = 6 * (N_sz * N_sz) + 6 * N_sz := by
              rw [Nat.mul_add, ← Nat.mul_assoc N_sz 6 N_sz, Nat.mul_comm N_sz 6, Nat.mul_assoc 6 N_sz N_sz]
            have hd2 : N_sz * (6 * N_sz + 8) = 6 * (N_sz * N_sz) + 8 * N_sz := by
              rw [Nat.mul_add, ← Nat.mul_assoc N_sz 6 N_sz, Nat.mul_comm N_sz 6, Nat.mul_assoc 6 N_sz N_sz, Nat.mul_comm N_sz 8]
            rw [hd1] at hc1
            rw [hd2] at hc2
            simp only [Nat.mul_assoc] at hc1 hc2 ⊢
            omega))
    have hb_head : (h + 2 + 2 * ↑z) + 2 * ↑(c - 1) + 4 =
        b_word + 2 * ↑(([] : List Pr).length + 1 + (0 + (c - 1) + 0) + 1) := by
      dsimp [b_word]; simp; omega
    have hrc_head :
        rc ([] ++ [.pO] ++ List.replicate 0 .pX ++ List.replicate (c - 1) .pG ++
            List.replicate 0 .pX ++ [.pU]) ++ (rc (List.replicate (z + 1) .pO) ++ [true,false]) =
        rc ([.pO] ++ List.replicate (c - 1) .pG ++ [.pU]) ++ (rc (List.replicate (z + 1) .pO) ++ [true,false]) := by
      simp
    rw [← hb_head, hrc_head] at hRounds
    have hHead := head_setup (c - 1) (h + 2 + 2 * ↑z) (rc (List.replicate (z + 1) .pO) ++ [true,false])
      (blocksG G ++ rest) hRounds
    have hU := uloop z 1 (h + 2) [true,false]
      (cells (List.replicate (c - 1 + 1) .pX ++ .pU :: (blocksG G ++ rest))) (by
        have h1z : 1 + z = z + 1 := by omega
        rw [h1z]
        exact hHead)
    have hOpen := opening h (cells (List.replicate z .pU) ++
        cells (List.replicate (c - 1 + 1) .pX ++ .pU :: (blocksG G ++ rest))) (by
      exact hU)
    refine ev_mono ?_ hOpen
    have hGlen : G.length ≤ N_sz := by
      have := Worm.length_le_wormSize G
      omega
    have hpow : N_sz ^ 3 = N_sz * N_sz * N_sz := by
      change N_sz ^ 2 * N_sz = N_sz * N_sz * N_sz
      rw [Nat.pow_two]
    rw [hpow]
    have hsq_ge : 2 * N_sz ≤ N_sz * N_sz := Nat.mul_le_mul_right N_sz hN5
    have hcu_ge : 2 * (N_sz * N_sz) ≤ N_sz * N_sz * N_sz := by
      have := Nat.mul_le_mul_right (N_sz * N_sz) hN5
      simpa [Nat.mul_assoc] using this
    have hround_step : 8 * N_sz * N_sz + 22 * N_sz + 16 ≤ 23 * (N_sz * N_sz) := by
      have : 8 * N_sz * N_sz = 8 * (N_sz * N_sz) := Nat.mul_assoc 8 N_sz N_sz
      omega
    have hrounds_tot : G.length * (8 * N_sz * N_sz + 22 * N_sz + 16) ≤ 23 * (N_sz * N_sz * N_sz) := by
      calc G.length * (8 * N_sz * N_sz + 22 * N_sz + 16)
        _ ≤ N_sz * (23 * (N_sz * N_sz)) := Nat.mul_le_mul hGlen hround_step
        _ = 23 * (N_sz * N_sz * N_sz) := by
          rw [← Nat.mul_assoc N_sz 23, Nat.mul_comm N_sz 23, Nat.mul_assoc 23 N_sz, Nat.mul_assoc N_sz N_sz]
    have htail_step :
        ((12 * N_sz * N_sz + 14 * N_sz + 1) + (8 * N_sz * N_sz + 20 * N_sz + 9)) +
        (2 * (c - 1) + 6) + 2 * z + 10 ≤ 23 * (N_sz * N_sz * N_sz) := by
      have h12 : 12 * N_sz * N_sz = 12 * (N_sz * N_sz) := Nat.mul_assoc 12 N_sz N_sz
      have h8 : 8 * N_sz * N_sz = 8 * (N_sz * N_sz) := Nat.mul_assoc 8 N_sz N_sz
      omega
    omega
  rcases hEv with ⟨cf, dt, hdt_le, hs, rfl⟩
  have hdt_pos : 1 ≤ dt := by
    cases dt with
    | zero =>
      have heq_cfg : D25 (Y ++ List.replicate z 0) h = target := hs.1
      have hhead := congrArg Spec.Config.head heq_cfg
      dsimp [D25, DSeq25, target] at hhead
      omega
    | succ _ => omega
  have hpow_le : N_sz ^ 3 ≤ (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3 :=
    Nat.pow_le_pow_left (by dsimp [N_sz]; omega) 3
  have hdt_ub : dt ≤ C_pos25 * (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3 :=
    Nat.le_trans hdt_le (Nat.mul_le_mul_left C_pos25 hpow_le)
  exact ⟨dt, hdt_pos, hdt_ub, hs.1, stepsNoMark_no_mark22 hs⟩

end Guard
