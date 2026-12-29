import HeapBounds.PartnerWeights
import HeapBounds.HeldSites

/-!
# Information retained before filling a pair

The transcript fixes the four seven-key types and the code of
every fully prepared row. A reserved row has no such code.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 60000

variable {v w : Val} {l r : Log}

theorem consume {A : Type} {q : Cmd A} {a b : A} {k j : A → Prog}
    (e : Executes q v l a) (f : Executes q w r b)
    (eq : trace (q k) v = trace (q j) w) : a = b ∧ trace (k a) v = trace (j b) w := by
  rw [e.log,f.log] at eq
  have same : l = r ∧ a = b := by
    rcases List.prefix_or_prefix_of_prefix (List.prefix_append l (trace (k a) v))
      (eq.symm ▸ List.prefix_append r (trace (j b) w)) with p|p
    · exact unique_return e f p
    · obtain ⟨u,z⟩ := unique_return f e p
      exact ⟨u.symm,z.symm⟩
  rw [same.1] at eq
  exact ⟨same.2,List.append_cancel_left eq⟩

def kinds (a : ReadyInput) (v : Val) := (kind (a.a.view v),kind (a.b.view v))
def tag (a : ReadyInput) (v : Val) :=
  OrdinaryFifteen.tag (v a.x) (a.a.view v) (a.b.view v)

theorem two (a b : SevenInput) {f g : Block → Block → Prog}
    (eq : trace (a.make fun u => b.make (f u)) v = trace (a.make fun u => b.make (g u)) w) :
    kind (a.view v) = kind (a.view w) ∧ kind (b.view v) = kind (b.view w) := by
  obtain ⟨x,l,p,_⟩ := a.build v
  obtain ⟨y,r,q,_⟩ := a.build w
  obtain ⟨z,s,u,_⟩ := b.build v
  obtain ⟨t,m,h,_⟩ := b.build w
  obtain ⟨a',rest⟩ := consume (k:=fun u => b.make (f u)) (j:=fun u => b.make (g u)) p q eq
  obtain ⟨b',_⟩ := consume (k:=f x) (j:=g y) u h rest
  exact ⟨(MarkedBuild.seven_kind p).symm.trans ((congrArg kind a').trans (MarkedBuild.seven_kind q)),
     (MarkedBuild.seven_kind u).symm.trans ((congrArg kind b').trans (MarkedBuild.seven_kind h))⟩

theorem ready (a : ReadyInput) {f g : Ready → Prog}
    (eq : trace (a.make f) v = trace (a.make g) w) :
    kinds a v = kinds a w ∧ tag a v = tag a w := by
  obtain ⟨x,l,p,_⟩ := a.build v
  obtain ⟨y,r,q,_⟩ := a.build w
  obtain ⟨z,_⟩ := consume (k:=f) (j:=g) p q eq
  have h := two a.a a.b (f:=fun u t => fillReady a.x u t f)
      (g:=fun u t => fillReady a.x u t g) (v:=v) (w:=w) eq
  exact ⟨Prod.ext h.1 h.2, (read_ready p).1.symm.trans
    ((congrArg Ready.code z).trans (read_ready q).1)⟩

theorem orient (a b : SevenInput) (j : ReadyInput) (k : Staged → Prog)
    (x y : ℕ) (v w : Val)
    (eq : trace ((⟨x,y,a,b,j⟩ : Inventory31).make k) v =
          trace ((⟨x,y,a,b,j⟩ : Inventory31).make k) w) :
    kind (a.view v) = kind (a.view w) ∧ kind (b.view v) = kind (b.view w) ∧
    kinds j v = kinds j w ∧ tag j v = tag j w := by
  let c := fun (d : Duo) => j.make (fun t => k ⟨x,y,d,t⟩)
  simp only [Inventory31.make] at eq
  obtain ⟨p,l,m,_⟩ := orientTwo_build a b v
  obtain ⟨q,r,n,_⟩ := orientTwo_build a b w
  obtain ⟨_,rest⟩ := consume (k:=c) (j:=c) m n eq
  have z := ready j (f:=fun t => k ⟨x,y,p,t⟩) (g:=fun t => k ⟨x,y,q,t⟩) (v:=v) (w:=w) rest
  let g := fun (u t : Block) => greater u.root t.root (c ⟨u,t⟩) (c ⟨t,u⟩)
  simp only [orientTwo] at eq
  have left := two a b (f:=g) (g:=g) (v:=v) (w:=w) eq
  exact ⟨left.1,left.2,z⟩

theorem parallelPair (a b : ReadyInput) (y : ℕ) (k : (Ready × Ready) → Prog) (v w : Val)
    (eq : trace ((⟨y,a,b⟩ : Input).build k) v = trace ((⟨y,a,b⟩ : Input).build k) w) :
    (kinds a v = kinds a w ∧ tag a v = tag a w) ∧
    (kinds b v = kinds b w ∧ tag b v = tag b w) := by
  let j := fun (p : Ready) => b.make fun q => k (p,q)
  simp only [Posterior.Exact.Twin31.Input.build] at eq
  obtain ⟨p,l,m,_⟩ := a.build v
  obtain ⟨q,r,n,_⟩ := a.build w
  obtain ⟨_,rest⟩ := consume (k:=j) (j:=j) m n eq
  exact ⟨ready a (f:=j) (g:=j) (v:=v) (w:=w) eq,
    ready b (f:=fun t => k (p,t)) (g:=fun t => k (q,t)) (v:=v) (w:=w) rest⟩

def twin (i : Inventory31) : Input :=
  ⟨i.y,⟨i.x,i.a,i.b⟩,i.partner⟩

def trail (i : Inventory31) (reserved : Bool) :=
  if reserved then history i else order (twin i)

variable {σ τ : Ranks 31}

theorem tracks (i : Inventory31) {reserved : Bool} (eq : trail i reserved σ = trail i reserved τ) :
    kinds (twin i).left (value σ) = kinds (twin i).left (value τ) ∧
    kinds (twin i).right (value σ) = kinds (twin i).right (value τ) ∧
    tag (twin i).right (value σ) = tag (twin i).right (value τ) ∧
    (reserved = false → tag (twin i).left (value σ) = tag (twin i).left (value τ)) := by
  cases reserved with
  | true =>
    simp only [trail,ite_true,history] at eq
    obtain ⟨a,b,c,d⟩ := orient i.a i.b i.partner stop i.x i.y (value σ) (value τ) eq
    exact ⟨Prod.ext a b,c,d,by simp⟩
  | false =>
    simp only [trail,Bool.false_eq_true,ite_false,order] at eq
    obtain ⟨l,r⟩ := parallelPair (twin i).left (twin i).right i.y stop (value σ) (value τ) eq
    exact ⟨l.1,r.1,r.2,fun _ => l.2⟩

abbrev both := twin local31
theorem inputs : both.keys.Perm (List.range 31) := local_labels
abbrev observed := trail local31

theorem features {reserved : Bool} (eq : observed reserved σ = observed reserved τ) :
    kinds both.left (value σ) = kinds both.left (value τ) ∧
    kinds both.right (value σ) = kinds both.right (value τ) ∧
    tag both.right (value σ) = tag both.right (value τ) ∧
    (reserved = false → tag both.left (value σ) = tag both.left (value τ)) :=
  tracks local31 eq

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.inputs
#print axioms HeapBounds.HeldSites.Calendar.features
