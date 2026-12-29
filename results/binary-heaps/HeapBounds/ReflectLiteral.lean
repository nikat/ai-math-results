import HeapBounds.ReflectStep

/-! The intermediate values are put in literal form to bound peak
memory in the kernel. The generated terms will be checked against
the recursive definition by the independent equality test below. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect

def sameI : I → I → Bool
  | .nil, .nil => true
  | .node n l r, .node m p q => decide (n=m) && sameI l p && sameI r q
  | _,_ => false

theorem sameI_eq {x y : I} (h : sameI x y = true) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [sameI]
  | node n l r hl hr =>
    cases y with
    | nil => simp [sameI] at h
    | node m p q =>
      simp only [sameI,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [h.1.1,hl h.1.2,hr h.2]

def same (x y : Form) :=
  decide (x.n=y.n) && decide (x.root=y.root) && sameI x.left y.left && sameI x.right y.right

theorem same_eq {x y : Form} (h : same x y = true) : x = y := by
  cases x
  cases y
  simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [h.1.1.1,h.1.1.2,sameI_eq h.1.2,sameI_eq h.2]

open Lean

private def exprI : I → Expr
  | .nil => mkConst ``I.nil
  | .node n l r => mkApp3 (mkConst ``I.node) (toExpr n) (exprI l) (exprI r)

private def exprForm (x : Form) : Expr :=
  mkApp4 (mkConst ``Form.mk) (toExpr x.n) (toExpr x.root) (exprI x.left) (exprI x.right)

elab "formationWitness" : term => return exprForm (mid .formation)
elab "visitWitness" : term => return exprForm (mid .firstVisit)

end HeapBounds.TermCheck.PrefixData.Reflect
