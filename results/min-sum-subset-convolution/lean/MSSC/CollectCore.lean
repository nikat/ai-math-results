import MSSC.CollectBatch
import MSSC.CollectPacket

/-! The output of a single tensor invocation can populate multiple
packets. The same kernel can also be invoked on successive sublists. -/
namespace MSSC.RAM.Flow.CollectK
open Covering Covering.Bundle

variable {H W V a b n r : Nat} {m t : Mem}

variable {α : Type} {β k i : Nat} {f g h : Table n} {pos : 0 < V}
    (parts : List α) (part : α → Part n) (dest : α → Nat)
    (rows : α → Join.Label n → Nat) (labels : α → List (Join.Label n))
    {xs ys : List Request}

variable {q : Nat} (base work : α → Nat)

theorem packets_eval (hk : k ≤ β) (fits : V ≤ 2^q) (bits : AxisK.digits n β q+4 ≤ W)
    (rd : Batch parts part (slotOf base labels) rows labels β k f g h i b H W q pos m)
    (perm : xs.Perm (allRequests parts part (slotOf base labels) rows labels β k f g h i V))
    (space : ∀ x ∈ parts, slotOf base labels x < a ∨ a+4*xs.length ≤ slotOf base labels x)
    (low : ∀ x ∈ parts, 80 ≤ base x) (sep : PacketApart parts base labels)
    (keys : ∀ x ∈ parts, (labels x).Perm (part x).keys)
    (blankIn : ∀ x ∈ parts, QuotaK.Tape m (base x) (blank (part x) i (work x) (labels x)))
    (zero : m 2 = 0) (one : m 3 = 1) (ptr : m 24 = a) (rem : m 25 = xs.length)
    (bank : m 29 = b) (mod : m 46 = V) (input : QuotaK.Tape m a (tape xs))
    (lo : 80 ≤ a) (last : Addr H W (a+4*xs.length)) :
    ∃ t, Eval H W command m t (23*(parts.map fun x => (part x).keys.length).sum+1) ∧
      (∀ x ∈ parts, QuotaK.Tape t (base x)
        (StageK.packet (part x) β k f g h i V (work x) (labels x))) ∧
      (∀ j, safe j → j ∉ parts.map (slotOf base labels) → t j = m j) := by
  have room : Enough W m xs :=
    enough_parts parts part _ rows labels perm sep.nodup keys rd.whole pos rd.width
      (fun x hx => blank_zero _ (blankIn x hx))
  obtain ⟨t,ev,_,delta,frame⟩ := batch_eval parts part _ rows labels hk fits bits rd perm space
    (ys:=[]) (by simp) zero one ptr rem bank mod input lo last (by simpa using room)
  have post := install_packets β k f g h part i V parts base work rows labels low sep keys
    blankIn perm (t:=t) (fun j hj => delta j (by unfold safe; omega))
  have len := perm.length_eq.trans (requests_total_length β k f g h i V parts part
    (slotOf base labels) rows labels keys)
  rw [len] at ev
  exact ⟨_,ev,post.1,frame⟩

end MSSC.RAM.Flow.CollectK
