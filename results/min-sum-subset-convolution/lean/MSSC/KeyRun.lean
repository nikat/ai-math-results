import MSSC.KeySum
import MSSC.ShapeCore
import MSSC.KeyControl

/-! One key uses the shared source to count every passing pair.
The other keys reuse all temporary storage. -/
namespace MSSC.RAM.Flow.KeyK
open Covering Covering.Tier Covering.Join AxisK

variable {n β k q Q d H W A r : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def within (s : Plan n) (d : Nat) := s.limit (ShapeK.base s d)

theorem within_eq : within s d = d+21+12*s.B.length+4*n+18*2^n := by
  rw [within,Plan.limit_eq,ShapeK.base_eq]
  omega

structure KeyReady (β k q Q : Nat) (f g h : Table n) (m : Mem) (d : Nat) : Prop where
  fixed : ShapeK.Fixed s u m d
  prepared : AxisK.Prepared β k q f g h s.r m
  modulus : m 46 = Q

def kept (i : Nat) := QuotaK.retained i ∧ i ≠ 43

instance (i : Nat) : Decidable (kept i) := by unfold kept; infer_instance

def Frame (s : Plan n) (d : Nat) (m t : Mem) :=
  ∀ j, kept j → j ≠ d+2 → j < ShapeK.base s d ∨ within s d ≤ j → t j = m j

theorem carry (h₀ : KeyReady s u β k q Q f g h m d) (lo : 135*2^n ≤ d)
    (fr : Frame s d m t) : KeyReady s u β k q Q f g h t d := by
  have pos := Nat.two_pow_pos n
  have base := ShapeK.base_eq (s:=s) (d:=d)
  refine ⟨ShapeK.fixed_keep s u h₀.fixed lo ?_,h₀.prepared.transfer ?_,
    (fr 46 (by decide) (by omega) (by omega)).trans h₀.modulus⟩
  · intro i hi
    exact fr _ (by unfold kept QuotaK.retained; omega) (by omega) (by omega)
  · intro i hi
    exact fr _ (by unfold kept QuotaK.retained; omega) (by omega) (by omega)

def count := Cmd.seq ShapeK.command QuotaK.tally

theorem count_eval (key : Index n) (rd : KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (group : m 43 = key.val) (lo : 135*2^n ≤ d) (far : Addr H W (within s d)) :
    ∃ t l, l ≤ ShapeK.keyPrice s.B.length n + s.tallyKeyCost (digits n β q) u key.val ∧
      Eval H W count m t l ∧ t 27 = ↑(s.hits u Q (X β k f g h s.r)
        (Y β k f g h s.r) (Z β k f g h s.r) key.val) ∧
      QuotaK.Frame (ShapeK.base s d) (within s d) m t := by
  have P := rd.prepared
  have B := ShapeK.base_eq (s:=s) (d:=d)
  have pow := Nat.two_pow_pos n
  obtain ⟨v,l,time,init,source,keep⟩ := ShapeK.command_eval s u key rd.fixed P.scaled.arrays.size
    P.head.y P.head.x group (by unfold digits at bits; omega) lo
    (far.down (by unfold within Plan.limit; omega))
  have prep := P.transfer (t:=v) (fun i hi =>
    keep i (by unfold QuotaK.retained; omega) (by omega))
  obtain ⟨t,r,lim,run,out,_,fr⟩ := s.tally_eval u key prep hk pos fits bits source
    ((keep 43 (by decide) (by omega)).trans group)
    ((keep 46 (by decide) (by omega)).trans rd.modulus) (by omega) far
  refine ⟨_,_,?_,init.seq run,out,?_⟩
  · rw [Plan.tallyKeyCost_eq]
    omega
  · intro j hj away
    exact (fr j hj away).trans (keep j hj (by unfold within Plan.limit Plan.raw at away; omega))

end MSSC.RAM.Flow.KeyK
