import ClockSpectra.TraceFourNormalize

/-! An equal split with an odd identity forces four singleton rows. -/
namespace ClockSpectra.Trace.Four.Stage
variable {P : Rules} {s : Stage P} {w : Word}

def EvenSplit (s : Stage P) := ∀ x, s.q x = 2
def Uniform (s : Stage P) := ∀ x y, s.visit x y = 1

theorem two_rows (ho : s.EvenSplit) (w : Word) (x : Bool) :
    l (s.sub x w) = 2*k w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    specialize ih (x ^^ ClockSpectra.parity (s.u i))
    unfold k l at *
    rw [sub,List.count_append,List.count_cons]
    by_cases hi : i = 1
    · subst i
      have h : (s.r 1 x).count 0 = 2 := ho x
      simp only [beq_self_eq_true,ite_true]; omega
    · simp [s.noY hi,hi,ih]

theorem sub_append (s : Stage P) (x : Bool) (u v : Word) :
    s.sub x (u ++ v) = s.sub x u ++ s.sub (x ^^ ClockSpectra.parity (u.flatMap s.u)) v := by
  induction u generalizing x with
  | nil => simp [sub]
  | cons i u ih => simp [sub,ih,parity_append]

theorem both (ho : s.EvenSplit) (w : Word) (y z : Bool) :
    (k (s.sub y (s.sub false w)) + k (s.sub z (s.sub true w)))%2 =
      (((s.visit false false : Int) + s.visit true false)*k w)%2 := by
  induction w generalizing y z with
  | nil => simp [sub,k]
  | cons i w ih =>
    have local' (x a : Bool) : k (s.sub a (s.r i x))%2 =
        ((s.visit x false : Int)*k [i])%2 := by
      by_cases hi : i = 1
      · subst i
        have ht := s.visit_sum x
        rw [ho x] at ht
        change (s.visit x a : Int)%2 = ((s.visit x false : Int)*1)%2
        cases a <;> omega
      · simp [k,s.zeroX (s.noY hi x),hi]
    have hy := local' false y
    have hz := local' true z
    have he : k (i::w) = k [i] + k w := by
      unfold k
      rw [List.count_cons,List.count_cons,List.count_nil]; omega
    rw [sub,sub,sub_append,sub_append,he,Int.mul_add,Int.add_mul]
    generalize (y ^^ ClockSpectra.parity ((s.r i false).flatMap s.u)) = a
    generalize (z ^^ ClockSpectra.parity ((s.r i true).flatMap s.u)) = b
    have e := ih a b
    have f := ih b a
    unfold k at *
    cases ClockSpectra.parity (s.u i) <;>
      simp only [List.count_append,Bool.xor_true,Bool.xor_false,
        Bool.not_true,Bool.not_false] <;> omega

theorem neither (ho : ∀ x y, s.visit x y %2 = 0) (w : Word) (x y : Bool) :
    k (s.sub y (s.sub x w))%2 = 0 := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    have hy : k (s.sub y (s.r i x))%2 = 0 := by
      by_cases hi : i = 1
      · subst i
        have ht := ho x y
        change (s.visit x y : Int)%2 = 0
        omega
      · simp [k,s.zeroX (s.noY hi x)]
    rw [sub,sub_append]
    specialize ih (x ^^ ClockSpectra.parity (s.u i)) (y ^^ ClockSpectra.parity ((s.r i x).flatMap s.u))
    unfold k at *
    rw [List.count_append]
    omega

theorem equal_forces_uniform (ho : s.EvenSplit) (hw : s.Odd) : s.Uniform := by
  have eq : s.Eqn (fun _ _ => 0) s.score (s.a + 4*(s.b : Int)) 0 := by
    intro u hu x
    rw [hu.recursion,two_rows ho]
    grind
  obtain ⟨f,d,e,hg,hd,he⟩ := reduce eq (by have := s.pos; omega)
  have h0 := he rfl
  subst e
  have hd' := hd.resolve_right (by decide)
  have heq {u : Word} (hu : s.Good u) (x : Bool) :
      2*f (s.sub x u) = f u + d*k u := by simpa using hg u hu x
  have hp {u : Word} (hu : s.Good u) : f u %2 = k u %2 := by
    have := heq hu false
    have := times_odd hd' (k u)
    omega
  have par {u : Word} (hu : s.Good u) : l u %2 = 0 := by
    have := heq hu false
    have := heq hu true
    have := hp (hu.step false)
    have := hp (hu.step true)
    have := (s.kl u).1
    omega
  have diff {u : Word} (hu : s.Good u) :
      l u %4 = (2*k (s.sub false u) + 2*k (s.sub false (s.sub false u)) +
        2*k (s.sub false (s.sub true u)))%4 := by
    have hf := heq hu false
    have ht := heq hu true
    have hf' := heq (hu.step false) false
    have ht' := heq (hu.step true) false
    have := hp ((hu.step false).step false)
    have := hp ((hu.step true).step false)
    have := (s.kl u).1
    let j := k (s.sub false u) - k (s.sub true u)
    have hk : d*j = d*k (s.sub false u) - d*k (s.sub true u) := Int.mul_sub ..
    have hm : j%2=0 := by unfold j; have := par hu; omega
    have hh : (d*j)%4=j%4 := by
      rw [Int.mul_emod]
      rcases (show d%4=1 ∨ d%4=3 by omega) with h|h <;> rw [h] <;> omega
    unfold j at *
    omega
  obtain ⟨w,hw,hk⟩ := hw
  have hk' : k w %2=1 := by unfold k; omega
  have test (x : Bool) := diff (hw.step x)
  have hf := test false
  have ht := test true
  rw [two_rows ho] at hf ht
  let t := (s.visit false false : Int) + s.visit true false
  have hm (u : Word) := both ho u false false
  have hv : t%2=0 := by
    by_cases h : t%2=1
    · have aux (u : Word) : (k (s.sub false (s.sub false u)) +
          k (s.sub false (s.sub true u)))%2 = k u%2 :=
        (hm u).trans (times_odd h _)
      have := aux w
      have := aux (s.sub false w)
      have := aux (s.sub true w)
      have := par hw
      have := (s.kl w).1
      omega
    · omega
  have he : ∀ x y, s.visit x y %2 = 1 := by
    have h1 := s.visit_sum false
    have h2 := s.visit_sum true
    rw [ho false] at h1
    rw [ho true] at h2
    by_cases h : s.visit false false%2 = 1
    · unfold t at hv
      intro x y; cases x <;> cases y <;> omega
    · have hn : ∀ x y, s.visit x y%2 = 0 := by
        unfold t at hv
        intro x y; cases x <;> cases y <;> omega
      have := neither hn w false false
      have := neither hn (s.sub false w) false false
      have := neither hn (s.sub false w) true false
      omega
  intro x y
  have h := s.visit_sum x
  rw [ho x] at h
  have := he x y
  cases y <;> omega

end ClockSpectra.Trace.Four.Stage

