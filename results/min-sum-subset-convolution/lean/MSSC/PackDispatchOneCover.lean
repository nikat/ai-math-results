import MSSC.PackDispatchOne
import MSSC.PackCoverage

/-! Translate an occurrence in a single order to a hit of the
given histogram. The reverse direction uses the complete menu. -/
namespace MSSC.Edition2.Profile
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit k : ℕ}

namespace Sample
variable (s : Sample D) (slots : List ℕ) (ok : (List.range s.n).Perm slots)
    (l : Leg) (X Y Z : Parcel.Feed) (j : ℕ)

def witness : Prop :=
  let p := s.pattern slots ok s.t
  ∃ a : p.Place, ∃ u : p.Part,
    Evidence.gap X Y Z (p.A a u) (p.B a u) (p.T a) = 0 ∧
    Evidence.output l (p.A a u) (p.B a u) (p.T a) = j ∧
    0 < Evidence.weight X Y Z (p.A a u) (p.B a u) (p.T a)

theorem witnesses (large : s.height k ^ 2 ≤ s.n) :
    (∃ a : Fin (s.menu large).count,
       s.witness ((s.menu large).select a.val) (s.menu_valid large a.val) l X Y Z j) ↔
    Evidence.Hit s.n s.i s.j l X Y Z j := by
  constructor
  · rintro ⟨idx,a,u,zero,out,pos⟩
    have h := Pattern.Coverage.valid s _ (s.menu_valid large idx.val) s.t a u
    exact ⟨_,_,_,h.first,h.second,h.output,h.total,h.left,h.right,zero,out,pos⟩
  · rintro ⟨x,y,z,hx,hy,hz,union,left,right,zero,out,pos⟩
    have h : Pattern.Coverage.ValidMasks s.n s.i s.j x y z :=
      ⟨hx,hy,hz,left,right,union⟩
    obtain ⟨idx,lt,a,u,ax,by',tz⟩ :=
      (Pattern.Coverage.covers_iff s large s.t x y z).mpr
        ⟨hx,hy,left,right,h.apart,h.xor_eq.symm⟩
    subst x y z
    exact ⟨⟨idx,lt⟩,a,u,zero,out,pos⟩

end Sample

namespace Fixed.Single
variable {F : Fixed D c digit} {I : Type} {S : Scope I} {s : I → Sample D}

private theorem witness_eq (F : Fixed D c digit) (s : Sample D) (same : s.N = F.base.N)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots) (l : Leg)
    (X Y Z : Parcel.Feed) (j : ℕ) :
    (Order.ofSample F s same slots ok).profile.witness slots ok l X Y Z j ↔
      s.witness slots ok l X Y Z j := by
  obtain ⟨N,i,u,v,hd,hi,hl,hn,hN⟩ := s
  change N = F.base.N at same
  subst N
  rfl

theorem run (h : F.Single) (same : ∀ i, (s i).N = F.base.N)
    (A : Reads S (fun i => (s i).i)) (U : Reads S (fun i => (s i).l))
    (B : Reads S (fun i => (s i).j)) (N : Poly S.n (fun i => (s i).n))
    {slots : I → List ℕ} (ok : ∀ i, (List.range (s i).n).Perm (slots i))
    (order : VectorRead S slots) (code : Reads S (fun i => (s i).code))
    (l : Leg) {X Y Z : I → Parcel.Feed} (x : Parcel.Source S (fun i => (s i).n) X)
    (y : Parcel.Source S (fun i => (s i).n) Y) (z : Parcel.Source S (fun i => (s i).n) Z)
    {b : I → ℕ} (read : Reads S b) (cap : Poly S.n b) (pos : ∀ i, 0 < b i)
    (good : ∀ i, Evidence.Admissible (s i).n (b i) (X i) (Y i) (Z i))
    {dest : I → ℕ} (addr : Reads S S.h) (dst : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (init : ∀ i j, j < 80 → S.data i j = 0)
    (room : ∀ i, S.h i + F.reserve (s i).n ≤ dest i) :
    ∃ f, Increment S dest (fun i => 2^(s i).n)
      (fun i => ((s i).passCost digit + 1)*2^(2*Rounds.h (s i).n)) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔ (s i).witness (slots i) (ok i) l (X i) (Y i) (Z i) j) := by
  let v := fun i => Order.ofSample F (s i) (same i) (slots i) (ok i)
  have eq (i : I) : (v i).profile = s i := Order.profile_ofSample ..
  have info : Order.Input S v :=
    ⟨A,U,B,N,order,code.congr fun i => congrArg Sample.code (eq i).symm⟩
  obtain ⟨f,work,correct⟩ := h info l x y z read cap pos good addr dst reg init room
  have cost (i : I) : (v i).profile.passCost digit = (s i).passCost digit := by rw [eq]
  refine ⟨f,?_,fun i j => ⟨(correct i j).1,(correct i j).2.trans
    (witness_eq F (s i) (same i) (slots i) (ok i) l (X i) (Y i) (Z i) j)⟩⟩
  simp only [cost] at work
  exact work

end Fixed.Single
end
end MSSC.Edition2.Profile
