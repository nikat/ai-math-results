import GrundyPeriodicity
open Grundy

-- The m=1 case has b=5, p=22, r=34 and q=56.
example (G : Nat → Nat → Nat) (hG : IsSG 5 G) :
    G 25 26 = 1 ∧ G 47 60 = 3 ∧ G 21 34 = 2 ∧ G 77 90 = 3 :=
  sharpness_nat 1 (by decide) G hG

-- The first size above the directly checked window base is m=25.
-- These tests use the general theorem and do not evaluate the SG recursion.
example (G : Nat → Nat → Nat) (hG : IsSG 101 G) (x y : Nat) (h : x+2 ≤ y) :
    G (x+406) (y+10306) = G x y :=
  (periodicity_nat 25 (by decide) G hG).1 x y h

example (G : Nat → Nat → Nat) (hG : IsSG 101 G) :
    G 11118 21019 = G 406 10307 :=
  (periodicity_nat 25 (by decide) G hG).2 406 10307 (by decide) (by decide) (by decide)

example (G : Nat → Nat → Nat) (hG : IsSG 101 G) :
    G 405 10306 = 2 ∧ G 11117 21018 = 3 :=
  (sharpness_nat 25 (by decide) G hG).2.2

#check Grundy.thresholds
#print axioms Grundy.thresholds
#check Grundy.periodicity
#check Grundy.conjecture3_a2
#check Grundy.sharpness
#check Grundy.periodicity_nat
#print axioms Grundy.periodicity_nat_if
#print axioms Grundy.periodicity_nat
#print axioms Grundy.sharpness_nat
