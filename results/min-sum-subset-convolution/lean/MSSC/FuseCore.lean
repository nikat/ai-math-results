import MSSC.FuseRecords

/-! Simultaneous prefix tensor and disjoint suffix queries on the RAM. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s r b n Q u k w A B M L E H W x a c j h β : Nat}
variable {F : Factor p q s r} {T : Tensor3 p q s}

variable {xs : List (Item p b n)} {ys : List (Item q b n)} {m : Mem}

def capacity (p q s r b n Q : Nat) := Q*(volume p q s r n * 2^(b*n))

def degree (p q s r b j u : Nat) :=
  recordDegree (p*2^b) (q*2^b) (s*2^b) (r*2^b) j u

theorem linked_disjoint (ok : F.Exact T) (hx : Layer xs A) (hy : Layer ys B)
    {prog : Program} {pc : Nat} {state : State}
    (code : Contains prog pc ((command u (combined b F)).emit pc)) (init : At H W pc m state)
    (base : m 49 = x) (power : m 29 = n) (len : m 46 = Q)
    (start : 80 ≤ x) (last : Addr H W (origin x u Q+8*capacity p q s r b n Q))
    (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (pos : 0 < Q) (digit : 0 < u)
    (left : Source m H W a 4 5 M w (xs.map encode)) (right : Source m H W c 6 7 M w (ys.map encode))
    (sx : a+3*xs.length ≤ x ∨ origin x u Q+8*capacity p q s r b n Q ≤ a)
    (sy : c+3*ys.length ≤ x ∨ origin x u Q+8*capacity p q s r b n Q ≤ c)
    (size : n ≤ L) (he : E ≤ L) (limit : Q ≤ (L+β+2)^j * 2^E)
    (input : M+w ≤ (L+β+2)^h) (bits : (L+β+2)^groupWidthDegree (combined b F).widthConstant j u h ≤ W) :
    ∃ t l, let result := RAM.run prog state l
           At H W (pc+(command u (combined b F)).size) t result ∧
           (∀ (z : Word s n) (o : Word (2^b) n), suffixWeight o = A+B → ∀ target : Int,
             t (origin x u Q+2*capacity p q s r b n Q +
                 ((index (paired z o)).val*Q+(Cyclic.key pos target).val)) =
               filtered Q T xs ys z o target) ∧
           Source t H W a 4 5 M w (xs.map encode) ∧ Source t H W c 6 7 M w (ys.map encode) ∧
           (∀ j, sizeSafe j → j < x ∨ origin x u Q+8*capacity p q s r b n Q ≤ j → t j = m j) ∧
           l + 8*(capacity p q s r b n Q + block u Q) ≤
             (L+β+2)^degree p q s r b j u * (2^(E+L/u) * (volume p q s r n * 2^(b*n))) +
               18*(xs.length+ys.length) ∧
           result.elapsed ≤ state.elapsed + l*W^2 ∧ space result ≤ H*W := by
  have vol : span (p*2^b) (q*2^b) (s*2^b) (r*2^b) n Q = capacity p q s r b n Q := by
    rw [span,volume_pair,capacity]
  have two := Nat.two_pow_pos b
  obtain ⟨t,l,atEnd,out,keep₁,keep₂,frame,cost,time,mem⟩ :=
    linked_records (combined_exact b ok) code init base power len start (by rwa [vol])
      (Nat.mul_pos p₀ two) (Nat.mul_pos q₀ two) (Nat.mul_pos r₀ two) pos digit left right
      (by rwa [vol,List.length_map]) (by rwa [vol,List.length_map]) size he limit input bits
  rw [vol] at out frame cost
  rw [volume_pair,List.length_map,List.length_map] at cost
  exact ⟨t,l,atEnd,query_eq pos hx hy out,keep₁,keep₂,frame,cost,time,mem⟩

end MSSC.RAM.Flow.FuseK
