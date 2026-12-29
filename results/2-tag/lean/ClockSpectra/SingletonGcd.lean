import ClockSpectra.SingletonBase

/-! Arithmetic of identity lengths for two positive shifts and one
negative-mean source. -/
namespace ClockSpectra.Singleton
open Same Opposite
variable {α : Type} {P : Table α} {X B C : α} {k M : Nat}

def nonzero (P : Table α) := ∃ m, spectrum P m ∧ m ≠ zero

theorem nonzero.pulse_mem (h : nonzero P) : spectrum P pulse := by
  obtain ⟨_,hm,hm'⟩ := h
  exact spectrum_pulse hm hm'

theorem no_class (h : ¬nonzero P) : HasClass P .I := by
  intro m
  constructor
  · intro hm
    have he : m = zero := Classical.byContradiction fun hn => h ⟨_,hm,hn⟩
    exact fun i => congrFun he i
  · intro hm
    rw [show m = zero from funext hm]
    exact spectrum_zero _

theorem yes_class (h : nonzero P) (hs : ∀ m n, TokenLength P m n → m = zero) :
    HasClass P .II := by
  intro m
  constructor
  · intro hm
    obtain ⟨n,ht⟩ := (suffix_member_iff _ _).mp ⟨_,hm,rfl⟩
    exact fun i => congrFun (hs _ n ht) i
  · intro hm
    cases he : m 0
    · have hz : m = zero := by funext i; cases i with
                                | zero => exact he
                                | succ i => exact hm i
      rw [hz]; exact spectrum_zero _
    · have hp : m = pulse := by funext i; cases i with
                                 | zero => exact he
                                 | succ i => exact hm i
      rw [hp]; exact h.pulse_mem

theorem nonzero.some_id (h : nonzero P) :
    ∃ w : List α, w ≠ [] ∧ Realizes P (w.flatMap P) zero := by
  obtain ⟨n,_,w,hw,hid⟩ := (pulse_iff_consecutive P).mp h.pulse_mem
  exact ⟨w,fun hn => by rw [hn,List.length_nil] at hw;omega,hid⟩

theorem Base.source_bounded (h : Base P X B C k) (hn : nonzero P) : Bounded P (P X) := by
  obtain ⟨w,hw,hid⟩ := hn.some_id
  have hm := h.identity_needs hw hid
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
  rw [List.flatMap_append,List.flatMap_cons] at hid
  exact (bounded_append.mp (bounded_append.mp hid.1).2).1

theorem Base.gcd_necessary (h : Base P X B C k)
    (hg : Grade (op P true (P X)) (-(M : Int))) (hn : nonzero P) :
    Nat.gcd (M+1) (k-1) = 1 := by
  let d := Nat.gcd (M+1) (k-1)
  have dx : (d : Int) ∣ (M : Int)+1 := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have db : (d : Int) ∣ (k : Int)-1 := by
    rw [show (k : Int)-1 = ((k-1 : Nat) : Int) by have := h.pos; omega]
    exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  have mark (i) : ∃ n : Int, Grade (op P true (P i)) n ∧ (d : Int) ∣ 1-n := by
    rcases h.cover i with rfl|rfl|rfl
    · exact ⟨_,hg,by rw [show 1 - -(M : Int) = M+1 by omega]; exact dx⟩
    · rw [h.TB]
      exact ⟨_,.unit _,by rw [show 1-(k:Int) = -(k-1) by omega]; exact Int.dvd_neg.mpr db⟩
    · rw [h.TC]
      exact ⟨_,.unit _,by simp⟩
  have total (w : List α) : ∃ n : Int, Grade (op P true (w.flatMap P)) n ∧
      (d : Int) ∣ (w.length : Int)-n := by
    induction w with
    | nil => exact ⟨0,by simpa using Grade.unit 0, by simp⟩
    | cons i w ih =>
      obtain ⟨m,hm,hdm⟩ := mark i
      obtain ⟨n,hn,hdn⟩ := ih
      rw [List.flatMap_cons,op_append]
      refine ⟨_,hm.comp hn,?_⟩
      rw [List.length_cons,show ((w.length+1:Nat):Int)-(m+n)=1-m+(w.length-n) by omega]
      exact Int.dvd_add hdm hdn
  apply Nat.eq_one_of_dvd_one
  apply ((nonzero_iff_gcd_one P).mp hn).2
  rintro _ ⟨w,rfl,hw⟩
  obtain ⟨n,hg',hd⟩ := total w
  rw [(hg'.translation (token_op hw)).1,Int.sub_zero] at hd
  exact Int.ofNat_dvd.mp hd

/-- A negative shift of any positive magnitude can balance both a block
of k unit tokens and a single token of size k. -/
theorem Base.gap (h : Base P X B C k) {n j : Nat} {v : List α}
    (hv : Built P n v) (hb : Bounded P v) (hj : 0 < j)
    (ha : op P true v = T (-(j:Int))) {d : Nat}
    (hd : ∀ m, TokenLength P zero m → d ∣ m) : d ∣ k-1 := by
  have mult (i : Nat) : ∃ (u : List α) (m : Nat), Built P m u ∧ Bounded P u ∧
      op P true u = T (-((i*j : Nat):Int)) := by
    induction i with
    | zero => exact ⟨[],0,⟨[],rfl,rfl⟩,(realizes_nil P).1,by simp⟩
    | succ i ih =>
      obtain ⟨u,m,hu,hu',he⟩ := ih
      refine ⟨_,_,hu.mul hv,bounded_append.mpr ⟨hu',hb⟩,?_⟩
      rw [op_append,he,ha,T_add,Nat.succ_mul]; congr 1; omega
  obtain ⟨u,m,hu,hu',he⟩ := mult k
  have le : k ≤ k*j := Nat.le_mul_of_pos_right _ hj
  have ht := hu.mul (built_shifts P C (k*j-k))
  have ub := bounded_append.mpr ⟨hu',h.boundedS (k*j-k)⟩
  have e : op P true (u ++ shifts P C (k*j-k)) = T (-(k:Int)) := by
    rw [op_append,he,h.Ts,T_add]; congr 1; omega
  have left := hd _ (build_id (ht.mul (built_shifts P C k))
      (bounded_append.mpr ⟨ub,h.boundedS _⟩) (by
        rw [op_append,e,h.Ts,T_add,show -(k:Int)+k=0 by omega,T_zero]))
  have right := hd _ (build_id (ht.mul (built_one P B))
      (bounded_append.mpr ⟨ub,h.boundedB⟩) (by
        rw [op_append,e,h.TB,T_add,show -(k:Int)+k=0 by omega,T_zero]))
  have hg := Nat.dvd_sub left right
  rwa [show m+(k*j-k)+k-(m+(k*j-k)+1)=k-1 by omega] at hg

end ClockSpectra.Singleton
