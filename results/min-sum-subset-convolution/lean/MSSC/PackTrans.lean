import MSSC.PackStepPair

/-! Compose two reductions by making the source perturbation finer. -/
namespace MSSC.Pack
variable {X Y Z A B C I J K : Type} {m n : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}
  {P : I → J → K → Int}

theorem Linear.exchange {f : Row X} {g : Row Y} (h : Linear m f) (k : Linear n g)
    (p q : Int) (v : X → Y → Int) :
    f p (fun x => g q (v x)) = g q (fun y => f p (fun x => v x y)) := by
  induction h with
  | zero => exact (k.null q).symm
  | probe => rfl
  | add _ _ ih ik => dsimp only; rw [ih,ik,k.plus]
  | scale _ _ ih => dsimp only; rw [ih,k.mul_left]
  | mono _ _ ih => exact ih

def Step.trans (D : Step S T) (E : Step T P) : Step S P where
  deg := E.deg + (E.level+1)*D.deg
  level := (E.level+1)*D.level+E.level
  a := fun i q f => E.a i q (fun x => D.a x (q^(E.level+1)) f)
  b := fun j q f => E.b j q (fun y => D.b y (q^(E.level+1)) f)
  c := fun k q f => E.c k q (fun z => D.c z (q^(E.level+1)) f)
  ha := fun i => (E.ha i).compose _ (fun x => (D.ha x).raise _)
  hb := fun j => (E.hb j).compose _ (fun y => (D.hb y).raise _)
  hc := fun k => (E.hc k).compose _ (fun z => (D.hc z).raise _)
  matchT := by
    intro i j k
    apply (E.matchT i j k).nest D.level
    intro q pos
    let p := q^(E.level+1)
    have pp : 0 < p := Int.pow_pos pos
    have h := (E.ha i).lift q (p^D.level) p
      (fun x => E.b j q (fun y => E.c k q (fun z =>
        D.a x p (fun u => D.b y p (fun v => D.c z p (S u v))))))
      (fun x => E.b j q (fun y => E.c k q (T x y)))
      (fun x => (E.hb j).lift q _ _ _ _
        (fun y => (E.hc k).lift q _ _ _ _ (fun z => D.matchT x y z p pp)))
    obtain ⟨a,ha⟩ := h
    refine ⟨a,Eq.trans ?_ ha⟩
    apply congrArg (E.a i q)
    funext x
    rw [(D.ha x).exchange (E.hb j) p q (fun u y =>
      D.b y p (fun v => E.c k q (fun z => D.c z p (S u v))))]
    apply congrArg (E.b j q)
    funext y
    have e := fun u => (D.hb y).exchange (E.hc k) p q (fun v z => D.c z p (S u v))
    simp only [e]
    exact (D.ha x).exchange (E.hc k) p q (fun u z => D.b y p (fun v => D.c z p (S u v)))

end MSSC.Pack
