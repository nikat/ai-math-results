import HeapBounds.PrefixCertificate

/-!
# Normalization of the conditional child prices

A basis evaluates any signed combination of child prices linearly.
The conditional first-visit pair at level six has dependent marginals.
The three accepted pair weights are summed before normalizing.
-/
namespace HeapBounds.TermCheck.PrefixData
open Truncation Routing Fast Sparse Pricing Payload
noncomputable section
set_option maxHeartbeats 2000000

def combine (s t : ℝ) (f g : Guard.Price) : Guard.Price :=
  fun w => s * f w + t * g w

theorem Basis.combine_value (a : Basis) (s t : ℝ) (f g : Guard.Price) :
    a.value (combine s t f g) = s * a.value f + t * a.value g := by
  obtain ⟨n,h,l⟩ := a
  induction l with
  | nil => simp [value]
  | cons e l ih =>
    simp only [value,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Guard.Prefix.delta,combine]
    ring

def formationLeft (b : Book) := combine ((x-y)/u) (z/u) (b .low).price (b .nine).price

def formationRight (b : Book) := combine (t/v) 1 (b .safe).price
  (combine (-x/v) (-z/v) (b .low).price (b .nine).price)

def l₀ : ℝ := 4948879257710299/6534914496743424
def l₁ : ℝ := 1338738927314375/6534914496743424
def r₀ : ℝ := 135655896545568499/313675895843684352
def r₁ : ℝ := 100268871614816837/313675895843684352

def acceptedLeft (b : Book) := combine (l₀*(r₀+r₁)/accept6) (l₁*r₁/accept6)
  (b .left0).price (b .left1).price

def acceptedRight (b : Book) := combine (l₀*r₀/accept6) ((l₀+l₁)*r₁/accept6)
  (b .right0).price (b .right1).price

def raw {k s : ℕ} (p : Switch k s) :=
  ((sparseRun k 13).map (fun e => (e.2:ℝ)/2^112 * p.diff e.1)).sum

theorem reduced {k s : ℕ} {p : Switch k s} {a : ℝ} {d : Fast.Tree}
    {b : Book} {l : List Line} {v : ℝ}
    (ht : (sparseRun k 13).Perm (report d 13)) (hv : raw p = v)
    (he : a*v = (roots l).sum + full (items l b)) :
    Expansion p a d (roots l) (items l b) := by
  unfold Expansion
  rw [← (ht.map fun e => (e.2:ℝ)/2^112 * p.diff e.1).sum_eq]
  exact (congrArg (a * ·) hv).trans he

/-- These equations take the same input as Level.expand. They use
unweighted marginal prices, without clipping or quotas. -/
structure Marginals (p : Kernels) (b : Book) : Prop where
  formation6 : raw p.g6 =
    835274386110830744461341724767204358165261938709866923 /
    2789157380067616801121370341318543538193986928771072000 +
    g6l.value (b .oriented).price + g6r.value (b .directed).price
  formation7 : raw p.g7 =
    34530470196530180319764168664467817747213466077259515989 /
    117427951109503468826977100438733910515199770624000000000 +
    g7l.value (formationLeft b) + g7r.value (formationRight b)
  formation8 : raw p.g8 =
    233279382375555355815850725699039920606581791676711387515234489 /
    1594773882120574973700310667509627982020760242282888122226180096 +
    g8l.value (formationLeft b) + g8r.value (formationRight b)
  visit6 : raw p.j6 =
    2077773013994595728827086739512339277480646136556701 /
    4392373826878136694679323372155186674321239257907200 +
    j6l.value (acceptedLeft b) + j6r.value (acceptedRight b)
  visit7 : raw p.j7 =
    215736218115885245786235218967700564490184682427609557 /
    460501769056876348341086668387191805941959884800000000 + j7c.value (b .pool).price
  visit8 : raw p.j8 =
    2866803666453718689555944814723150636055091754470051503771 /
    12286961509165099879041486259069201827671234743384810717184 + j8c.value (b .pool).price

theorem Marginals.scaled {p : Kernels} {b : Book} (h : Marginals p b) :
    Expansions p b := by
  refine ⟨reduced (table6 13) h.formation6 ?_, reduced (table7 13) h.formation7 ?_,
    reduced (table8 13) h.formation8 ?_, reduced (table6 13) h.visit6 ?_,
    reduced (table7 13) h.visit7 ?_, reduced (table8 13) h.visit8 ?_⟩
  all_goals
    try simp only [formationLeft,formationRight,acceptedLeft,acceptedRight,Basis.combine_value]
    norm_num [roots,items,full,Line.roots,Line.items,Item.full,Endpoint.term,Slice.mul,
      Slice.real,g6Lines,g7Lines,g8Lines,j6Lines,j7Lines,j8Lines,l₀,l₁,r₀,r₁,
      q7,q8,scale6,scale7,scale8,accept6,w7,w6,v,u,x,y,z,t]
    ring

end
end HeapBounds.TermCheck.PrefixData

#print axioms HeapBounds.TermCheck.PrefixData.Marginals.scaled
