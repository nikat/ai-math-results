import MSSC.FloorFilterCarry

/-! The four choices are disjoint. A single cyclic equality tests all
floor coordinates, with no false negative and no duplicate offset. -/

namespace MSSC.FloorFilter.Packed
open MSSC.Filter MSSC.Select

theorem offset_lt (cs : List Lane) (i : Nat) : offset cs i < volume cs := by
  induction cs generalizing i with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    have a := (choice_bounds (i:=i%4) (eight c.1)).2
    have t := Nat.mul_le_mul_left (base c) (ih (i/4))
    rw [Nat.mul_succ] at t
    rw [offset,volume_cons]
    unfold base at *
    omega

private theorem split_code {a b r m n : Nat} (ha : a < r) (hb : b < r)
    (h : a+r*m=b+r*n) : a=b ∧ m=n := by
  have d := congrArg (· % r) h
  have t := congrArg (· / r) h
  have p : 0 < r := by omega
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at d
  simp only [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb] at t
  omega

theorem offset_inj (cs : List Lane) {i j : Nat}
    (a : i < 4^cs.length) (b : j < 4^cs.length) (e : offset cs i = offset cs j) : i=j := by
  induction cs generalizing i j with
  | nil => simp only [List.length_nil,Nat.pow_zero] at a b; omega
  | cons c cs ih =>
    rw [offset,offset] at e
    have t := split_code (choice_bounds (i:=i%4) (eight c.1)).2
      (choice_bounds (i:=j%4) (eight c.1)).2 e
    have q : i%4 = j%4 := by
      rcases Nat.lt_trichotomy (i%4) (j%4) with h|h|h
      · have k := choice_strict (eight c.1) h (by omega)
        omega
      · exact h
      · have k := choice_strict (eight c.1) h (by omega)
        omega
    simp only [List.length_cons,Nat.pow_succ] at a b
    have u := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr a)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr b) t.2
    omega

theorem offsets_nodup (cs : List Lane) : (offsets cs).Nodup := by
  rw [List.Nodup,offsets,List.pairwise_map]
  exact List.nodup_range.imp_of_mem fun hi hj h eq =>
    h (offset_inj cs (List.mem_range.mp hi) (List.mem_range.mp hj) eq)

theorem offsets_lt {cs : List Lane} {u : Nat} (hu : u ∈ offsets cs) :
    u < volume cs := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact offset_lt cs i

theorem offset_iff {cs : List Lane} (h : Good cs) (x y z : Int) :
    key cs x y z ∈ offsets cs ↔ accept cs x y z := by
  rw [key_eq h]
  simp only [offsets,List.mem_map,List.mem_range]
  induction cs with
  | nil =>
    exact ⟨fun _ _ hc => by contradiction,fun _ => ⟨0,Nat.zero_lt_one,rfl⟩⟩
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := lanes.mp h
    have ok : accept (c::cs) x y z ↔
        Pass (radix c.1) c.2.1 c.2.2 x y z ∧ accept cs x y z := by simp [accept]
    rw [ok,pass_iff hc,← ih hs,List.length_cons,Nat.pow_succ,encode]
    constructor
    · rintro ⟨i,hi,e⟩
      rw [offset] at e
      have a := split_code (choice_bounds (i:=i%4) (eight c.1)).2
        (difference_bounds hc x y z).2 e
      exact ⟨⟨i%4,by omega,a.1.symm⟩,
        ⟨i/4,(Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr hi,a.2⟩⟩
    · rintro ⟨⟨i,hi,a⟩,j,hj,b⟩
      refine ⟨i+4*j,by omega,?_⟩
      rw [offset,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hi,Nat.zero_add,a,b]

theorem sum_accept {cs : List Lane} (h : Good cs) {x y z : Int} (e : x+y=z) :
    accept cs x y z := by
  intro c hc
  have a := positive c.1
  have b := h c hc
  exact noFalseNegative (by omega) (by omega) e

theorem cyclic_iff {cs : List Lane} (h : Good cs) (x y z : Int) :
    (∃ u ∈ offsets cs, (word cs x + word cs y + bias cs) % volume cs =
      (word cs z + u) % volume cs) ↔ accept cs x y z := by
  have a : word cs x + word cs y + bias cs < volume cs := by
    rw [show word cs x + word cs y + bias cs =
      encode (fun c => value c x + value c y + radix c.1) cs from ?_]
    · apply encode_lt
      intro c hc
      have g := (value_range (h c hc) x).2
      have j := (value_range (h c hc) y).2
      unfold base
      omega
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      specialize ih (lanes.mp h).2
      unfold word bias at *
      rw [encode,encode,encode,encode,← ih,Nat.mul_add,Nat.mul_add]
      omega
  have d : word cs x + word cs y + bias cs = word cs z + key cs x y z := by
    have e := word_le h z
    unfold key
    omega
  rw [← offset_iff h,d]
  constructor
  · rintro ⟨u,hu,e⟩
    have le := key_lt h x y z
    have lu := offsets_lt hu
    have p := positive_volume cs
    have r := word_lt h z
    rw [Nat.mod_eq_of_lt (d ▸ a)] at e
    by_cases t : word cs z + u < volume cs
    · rw [Nat.mod_eq_of_lt t] at e
      rwa [show key cs x y z = u by omega]
    · rw [Nat.mod_eq_sub_mod (by omega : volume cs ≤ word cs z + u),
        Nat.mod_eq_of_lt (by omega)] at e
      omega
  · intro e; exact ⟨_,e,rfl⟩

end MSSC.FloorFilter.Packed
