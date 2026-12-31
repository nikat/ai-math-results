import MSSC.HistBuild
import MSSC.RingExecute

/-! Fill both inputs without changing the tensor header or the raw
streams. Each stream may be on either side of the workspace. -/
namespace MSSC.RAM.Flow.HistK
open Kron Cyclic

variable {p q n H W y a b i r P Q w k B u L V R : Nat} {m t : Mem}
open SliceK RingK
variable {s x c d : Nat} {xs : List (Point p n)} {ys : List (Point q n)}

def Source (m : Mem) (H W a sp len L w : Nat) (xs : List (Point p n)) :=
  m sp = a ∧ m len = xs.length ∧ 80 ≤ a ∧ Addr H W (a+3*xs.length) ∧
  Stream m a xs ∧ Sound L w xs

def Separate (a l b N : Nat) := b+N ≤ a ∨ a+3*l ≤ b

theorem Source.change {sp len : Nat} (src : Source m H W a sp len L w xs)
    (hs : 4 ≤ sp ∧ sp < 10) (hc : 4 ≤ len ∧ len < 10)
    (preserve : ∀ j, (4 ≤ j ∧ j < 10) ∨ (a ≤ j ∧ j < a+3*xs.length) → t j = m j) :
    Source t H W a sp len L w xs :=
  ⟨(preserve _ (.inl hs)).trans src.1,(preserve _ (.inl hc)).trans src.2.1,
    src.2.2.1,src.2.2.2.1,stream_congr src.2.2.2.2.1 (fun j lo hi => preserve j (.inr ⟨lo,hi⟩)),
    src.2.2.2.2.2⟩

def InputsAt (p n Q base : Nat) (pos : 0 < Q) (xs : List (Point p n)) (m : Mem) :=
  ∀ (i : Fin Q) (b : Word p n), m (base+(i.val*p^n+(index b).val)) =
    histogram pos (bucket xs b) i

def both (p q : Nat) := Cmd.seq (build p 4 5 26) (build q 6 7 28)

theorem both_eval {C : Nat}
    (args : Inputs x b y d n m) (len : m 46 = Q)
    (left : Source m H W a 4 5 L w xs) (right : Source m H W c 6 7 L w ys)
    (first : 80 ≤ x) (second : 80 ≤ y) (after : x+Q*p^n ≤ y)
    (last : Addr H W (y+Q*q^n))
    (sx : Separate a xs.length x (Q*p^n)) (tx : Separate c ys.length x (Q*p^n))
    (sy : Separate c ys.length y (Q*q^n))
    (pp : 0 < p) (pq : 0 < q) (pos : 0 < Q)
    (hp : p ≤ 2^C) (hq : q ≤ 2^C) (fits : Q ≤ 2^k) (bits : width C n k L w ≤ W) :
    ∃ t, Eval H W (both p q) m t (cost p n Q xs.length + cost q n Q ys.length) ∧
      InputsAt p n Q x pos xs t ∧ InputsAt q n Q y pos ys t ∧
      (∀ j, j < 10 ∨ 25 < j → j < x ∨ x+Q*p^n ≤ j → j < y ∨ y+Q*q^n ≤ j → t j = m j) := by
  obtain ⟨z,o,sa,_,sb,_,pow⟩ := args
  obtain ⟨ptr,count,lo,bound,read,good⟩ := left
  obtain ⟨v,run,out,save⟩ := build_eval (src:=4) (cnt:=5) (dst:=26)
    (by decide) (by decide) (by decide) z o pow len ptr count sa pp pos lo first bound
    (last.down (by omega)) sx read good hp fits bits
  have header (j : Nat) (hj : j < 10 ∨ 25 < j) (low : j < 80) := save j hj (.inl (by omega))
  have read' : Source v H W c 6 7 L w ys := by
    apply right.change (by decide) (by decide)
    intro j hj
    have := right.2.2.1
    unfold Separate at tx
    exact save j (by omega) (by omega)
  obtain ⟨ptr',count',lo',bound',stream',good'⟩ := read'
  obtain ⟨t,run',out',save'⟩ := build_eval (src:=6) (cnt:=7) (dst:=28)
    (by decide) (by decide) (by decide)
    ((header _ (by decide) (by decide)).trans z) ((header _ (by decide) (by decide)).trans o)
    ((header _ (by decide) (by decide)).trans pow) ((header _ (by decide) (by decide)).trans len)
    ptr' count' ((header _ (by decide) (by decide)).trans sb) pq pos lo' second bound' last
    sy stream' good' hq fits bits
  refine ⟨_,run.seq run',?_,out',fun j hj l r => (save' j hj r).trans (save j hj l)⟩
  intro i f
  have := column_lt i (index f).isLt
  exact (save' _ (by omega) (.inl (by omega))).trans (out i f)

end MSSC.RAM.Flow.HistK
