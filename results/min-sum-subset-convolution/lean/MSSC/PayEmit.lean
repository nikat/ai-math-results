import MSSC.KeyRun
import MSSC.PayGroup
import MSSC.PayCopy

/-! Materialize one group in the reusable key workspace, then append
its report pairs to the output before that workspace is reused. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier Covering.Join AxisK

variable {n β k q Q b d H W : Nat} {f g h : Table n} {m : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def expected (β k q : Nat) (pos : 0 < Q) (f g h : Table n) :=
  OrderK.taggedOutput s.D u pos (X β k f g h s.r) (Y β k f g h s.r)
    (Z β k f g h s.r) s.ts s.js (digits n β q)

theorem expected_length (β k q : Nat) (pos : 0 < Q) (f g h : Table n) (i : Nat) :
    (expected s u β k q pos f g h i).length =
      s.hits u Q (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r) i :=
  tagged_length (.refl (expected s u β k q pos f g h i))

def emit := Cmd.seq ShapeK.command (.seq QuotaK.command copy)

theorem emit_eval (key : Index n) (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (hk : k ≤ β) (pos : 0 < Q) (fits : Q ≤ 2^q) (bits : digits n β q+4 ≤ W)
    (group : m 43 = key.val) (dst : m 55 = b) (lo : 135*2^n ≤ b)
    (sep : b+2*(expected s u β k q pos f g h key.val).length ≤ d-3)
    (far : Addr H W (KeyK.within s d)) :
    ∃ t l ds, l ≤ ShapeK.keyPrice s.B.length n +
        s.keyCost Q (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
          (digits n β q) u key.val + 11*(expected s u β k q pos f g h key.val).length + 8 ∧
      Eval H W emit m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 55 = ↑(b+2*(expected s u β k q pos f g h key.val).length : Nat) ∧
      OrderK.PairsTape t b ds ∧ ds.Perm (expected s u β k q pos f g h key.val) ∧
      (∀ j, QuotaK.retained j → j ≠ 55 →
        j < b ∨ b+2*(expected s u β k q pos f g h key.val).length ≤ j →
        j < ShapeK.base s d ∨ KeyK.within s d ≤ j → t j = m j) := by
  have P := rd.prepared
  have B := ShapeK.base_eq (s:=s) (d:=d)
  have pow := Nat.two_pow_pos n
  have cap : s.raw (ShapeK.base s d)+OrderK.region key ≤ KeyK.within s d := by
    have := OrderK.region_le key
    unfold KeyK.within Plan.limit
    omega
  obtain ⟨v,l,time,init,source,keep⟩ := ShapeK.command_eval s u key rd.fixed P.scaled.arrays.size
    P.head.y P.head.x group (by unfold digits at bits; omega) (by omega) (far.down (by omega))
  have prep := P.transfer (t:=v) (fun i hi =>
    keep i (by unfold QuotaK.retained; omega) (by omega))
  obtain ⟨w,r,ds,lim,run,out,perm,stop,_,fr,base,len⟩ :=
    QuotaK.command_registers_eval prep hk pos s.ht s.hj (s.left_good u key) (s.right_good u key)
      (s.left_perm u key) (s.right_perm u key) fits bits source
      (Nat.add_le_add_left (s.left_span u key) _) (Nat.add_le_add_left (s.right_span u key) _)
      (s.room u key _) ((keep 43 (by decide) (by omega)).trans group)
      ((keep 46 (by decide) (by omega)).trans rd.modulus) (by omega) (far.down cap)
  have same (j : Nat) (hj : QuotaK.retained j) (away : j < ShapeK.base s d ∨ KeyK.within s d ≤ j) :=
    (fr j hj (by omega)).trans (keep j hj (by unfold Plan.raw at cap; omega))
  have ptr := (same 55 (by decide) (by omega)).trans dst
  have bound := OrderK.region_bound s.D u Q (X β k f g h s.r) (Y β k f g h s.r)
    (Z β k f g h s.r) s.ht s.hj key
  have count := tagged_length perm
  have length : ds.length = (expected s u β k q pos f g h key.val).length := perm.length_eq
  rw [← count] at stop bound
  obtain ⟨t,ev,z,o,next,tape,save⟩ := copy_eval (ys:=[]) (b:=b) base len stop
    (by simpa using ptr) out trivial (tagged_fit perm (by unfold digits at bits; omega))
    (by omega) (by unfold Plan.raw Plan.labelsAt Plan.next; simp only [List.length_nil]; omega)
    (far.down (by omega))
  rw [List.length_nil,Nat.zero_add,length] at next save
  rw [List.nil_append] at tape
  refine ⟨_,_,_,?_,init.seq (run.seq ev),z,o,next,tape,perm,?_⟩
  · rw [Plan.keyCost_eq]
    omega
  · intro j hj ne off away
    exact (save j (by unfold copySafe; unfold QuotaK.retained at hj; omega)
      (by simp only [Nat.mul_zero,Nat.add_zero]; exact off)).trans (same j hj away)

end MSSC.RAM.Flow.PayK
