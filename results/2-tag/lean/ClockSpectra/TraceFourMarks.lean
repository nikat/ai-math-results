import ClockSpectra.TraceFourDescent

/-!
# A decreasing measure for concentrated stages

Mark each Y in the active word by fifteen times its physical position,
less (2a+16b) times its ordinal among the Y's. When the next stripe
is still concentrated, every difference of two marks is halved. If
all marks coincide the concentration continues forever.
-/
namespace ClockSpectra.Trace.Four.Stage
variable {P : Rules} {s : Stage P} {w : Word} {x y z : Bool}

def Simple (s : Stage P) (y : Bool) := s.r 0 y = [1]

theorem simple_next (hs : s.q z = 4) : (descend hs).Simple z := by
  change s.rew z 1 z = [1]
  simp [rew]

def credit (s : Stage P) (w : Word) :=
  15*(weight s.u w : Int) - (2*(s.a : Int)+16*s.b)*(w.count 0 : Int)

def marks (s : Stage P) : Word → List Int
  | [] => []
  | i::v => (if i = 0 then [0] else []) ++ (s.marks v).map (s.credit [i] + ·)

theorem credit_add (s : Stage P) (u v : Word) :
    s.credit (u++v) = s.credit u + s.credit v := by
  simp only [credit,weight,List.flatMap_append,List.length_append,List.count_append,
    Int.natCast_add,Int.mul_add]
  omega

theorem mark_append (s : Stage P) (u v : Word) :
    s.marks (u++v) = s.marks u ++ (s.marks v).map (s.credit u + ·) := by
  induction u with
  | nil => simp [marks,credit,weight]
  | cons i u ih =>
    rw [List.cons_append,marks,ih,List.map_append,marks,List.append_assoc,
        show s.credit (i::u) = s.credit [i] + s.credit u from s.credit_add [i] u]
    simp only [List.map_map,Function.comp_def,Int.add_assoc]

theorem mark_empty (s : Stage P) (hw : w.count 0 = 0) : s.marks w = [] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.count_cons] at hw
    have hn : i ≠ 0 := by intro e; simp [e] at hw
    simp [marks,hn,ih (by omega)]

def Full (s : Stage P) (x : Bool) (w : Word) := (s.sub x w).count 1 = w.count 0

theorem full_of_parity (hy : s.Simple y) (hw : w.count 1 = 0)
    (he : ∀ v ∈ s.marks w, v%2 = ((x ^^ y).toNat : Int)) : s.Full x w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.count_cons] at hw
    rw [marks] at he
    have hn : i ≠ 1 := by intro e; simp [e] at hw
    let r := x ^^ ClockSpectra.parity (s.u i)
    have tail : s.Full r w := by
      apply ih (by omega)
      intro v hv
      have hf := he (s.credit [i]+v) (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨v,hv,rfl⟩)))
      have hp : s.credit [i]%2 = ((s.u i).length : Int)%2 := by
        rcases (by decide : ∀ i : Token, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
          simp [credit,weight,-List.length_flatMap] <;> omega
      unfold r
      cases e : ClockSpectra.parity (s.u i) <;> cases x <;> cases y <;>
        simp [ClockSpectra.parity] at e <;> simp at hf ⊢ <;> omega
    change (s.sub (x ^^ ClockSpectra.parity (s.u i)) w).count 1 = w.count 0 at tail
    unfold Full
    rw [sub,List.count_append,tail,List.count_cons]
    by_cases hi : i=0
    · subst i
      have hf := he 0 (by simp)
      have hxy : x=y := by cases x <;> cases y <;> simp at hf ⊢
      unfold Simple at hy
      simp [hxy,hy,Nat.add_comm]
    · simp [s.noX hi,hi]

theorem split_full (h : s.Full x (i :: w)) :
    (s.r i x).count 1 = [i].count 0 ∧ s.Full (x ^^ ClockSpectra.parity (s.u i)) w := by
  have ht := (s.counts w).1
  have hi := s.countX i
  unfold Full at *
  rw [sub,List.count_append,List.count_cons] at h
  rw [List.count_cons,List.count_nil] at hi ⊢
  generalize (x ^^ ClockSpectra.parity (s.u i)) = r at h ⊢
  cases x <;> cases r <;> omega

theorem next_credit (hs : s.q z = 4) {i : Token} (hi : i ≠ 1)
    (h : (s.r i x).count 1 = [i].count 0) :
    2*(descend hs).credit (lower (s.r i x)) =
      s.credit [i]+15*(((x ^^ ClockSpectra.parity (s.u i)).toNat : Int)-x.toNat) := by
  have hp := s.noY hi x
  have hw := s.size i x
  rw [h,hp,Nat.mul_zero,Nat.add_zero] at hw
  have he : weight (descend hs).u (lower (s.r i x)) = weight s.u (s.r i x) :=
    congrArg List.length (s.lower_flat z hp)
  rw [credit,he,(lower_counts _).2,h,credit,show (descend hs).a=4*s.b by rfl,
    show (descend hs).b=s.a by rfl]
  have hh : weight s.u [i] = (s.u i).length := by simp [weight,-List.length_flatMap]
  rw [hh]
  rcases (by decide : ∀ i : Token, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    simp at hw ⊢ <;> omega

theorem next_marks (hs : s.q z = 4) (hy : s.Simple y)
    (hw : w.count 1 = 0) (ht : s.Full x w) :
    ((descend hs).marks (lower (s.sub x w))).map (2*·) =
      (s.marks w).map (· + 15*((y.toNat : Int) - x.toNat)) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.count_cons] at hw
    have hi : i ≠ 1 := by intro e; simp [e] at hw
    obtain ⟨h,tail⟩ := split_full ht
    have eq := ih (by omega) tail
    have head :
        ((descend hs).marks (lower (s.r i x))).map (2*·) =
          (if i=0 then [0] else []).map (· + 15*((y.toNat : Int) - x.toNat)) := by
      by_cases he : i = 0
      · subst i
        have hxy : x = y := by
          have hh := s.countX 0
          have h' : (s.r 0 y).count 1 = 1 := by rw [hy];rfl
          change (s.r 0 x).count 1 = 1 at h
          change (s.r 0 false).count 1+(s.r 0 true).count 1=1 at hh
          cases x <;> cases y <;> first | rfl | omega
        subst x
        rw [hy]
        simp [lower,marks]
      · have hn : (lower (s.r i x)).count 0 = 0 := by rw [(lower_counts _).2,h];simp [he]
        rw [mark_empty _ hn]
        simp [he]
    rw [sub,show ∀ u v, lower (u++v) = lower u ++ lower v from
      fun _ _ => List.map_append,mark_append,List.map_append,marks,List.map_append,head]
    congr 1
    have hw := next_credit hs hi h
    let c := (descend hs).credit (lower (s.r i x))
    have aux (L : List Int) : (L.map (c + ·)).map (2*·) = (L.map (2*·)).map (2*c + ·) := by
      simp [List.map_map,Function.comp_def,Int.mul_add]
    rw [aux,eq]
    unfold c
    rw [hw]
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro v _
    omega

end ClockSpectra.Trace.Four.Stage

