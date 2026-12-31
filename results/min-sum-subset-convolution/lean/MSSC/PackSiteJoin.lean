import MSSC.PackSiteBits

/-! Each generated row is charged to the appropriate product of
local scores. In the kernel test the auxiliary mask is empty. -/
namespace MSSC.Edition2.Masks.Join
open Mask RAM.Flow.Butterfly Binary Binary.Site MSSC.Edition2.Suffix

variable {n d i j l e o a h : Nat}

theorem to_left (hd : d < 2^n) (he : e < 2^n) (ho : o < 2^n)
    (ok : Left n d e o) (ae : ones n e = i) (ao : ones n o = l) :
    leftTest i l (unravel n d) (unravel n e) (unravel n o) = true := by
  simp only [leftTest,weight_num he,weight_num ho,ae,ao,beq_self_eq_true,Bool.and_true,beq_iff_eq]
  apply checked_num paired hd he ho
  intro u hu
  have b := ok u hu
  simp only [← bit_cell] at b
  cases f : bit d u <;> cases g : bit e u <;> cases q : bit o u <;> simp [paired,f,g,q] at b ⊢

theorem to_right (hd : d < 2^n) (ha : a < 2^n) (hh : h < 2^n)
    (ok : Right n d a h) :
    rightTest (unravel n d) (unravel n a) (unravel n h) = true := by
  rw [rightTest,beq_iff_eq]
  apply checked_num choices hd ha hh
  intro u hu
  have b := ok u hu
  rw [change,and_bit,off _ hu] at b
  simp only [← bit_cell] at b
  cases f : bit d u <;> cases g : bit a u <;> cases q : bit h u <;>
    simp [choices,f,g,q] at b ⊢

theorem to_kernel (hd : d < 2^n) (ha : a < 2^n) (ok : Sub n d a) (aj : ones n a = j) :
    kernelTest j (unravel n d) (unravel n a) (unravel n 0) = true := by
  simp only [kernelTest,weight_num ha,aj,beq_self_eq_true,Bool.and_true,beq_iff_eq]
  apply checked_num contains hd ha (Nat.two_pow_pos _)
  intro u hu
  have b := ok u hu
  have z : bit 0 u = false := by simp [bit]
  simp only [← bit_cell] at b
  cases f : bit d u <;> cases g : bit a u <;> simp [contains,f,g,z] at b ⊢

theorem as_donor (hd : d < 2^n) (ho : o < 2^n) (ha : a < 2^n) (ok : Apart n o a)
    (dim : n=i+j+l) (ao : ones n o = l) (aj : ones n a = j)
    (ae : ones n (remainder n o a ^^^ change n d a) = i) :
    donorTest i j l (unravel n d) (unravel n (remainder n o a)) (unravel n o) = true := by
  let x := remainder n o a
  let D := unravel n d
  let X := unravel n x
  let O := unravel n o
  have hx : x < 2^n := remainder_lt ho ha
  have ax : ones n x = i := by unfold x; have := remainder_count ok;omega
  have wx : weight X = i := (weight_num hx).trans ax
  have valid : prod (check distinct) D X O = 1 := by
    apply checked_num distinct hd hx ho
    intro u hu
    have b := ok u hu
    have c : cell x u = 1 - (cell o u + cell a u)%2 := by
      rw [show x = flip n (o ^^^ a) by rfl,off _ hu,xor_bit]
    simp only [← bit_cell] at b c
    cases f : bit x u <;> cases g : bit o u <;> simp [distinct,f,g] at b c ⊢ <;> omega
  have missing : hits blank D X O = j := by
    rw [hits_num blank hd hx ho,← aj]
    apply nsum_congr
    intro u hu
    change (blank _ _ _).toNat = cell a u
    have b := ok u hu
    have c : cell x u = 1 - (cell o u + cell a u)%2 := by
      rw [show x = flip n (o ^^^ a) by rfl,off _ hu,xor_bit]
    simp only [← bit_cell] at b c ⊢
    cases f : bit x u <;> cases g : bit o u <;> simp [blank,f,g] at b c ⊢ <;> omega
  have after : hits (Site.outside fst) D X O + hits (inside snd) D X O = i := by
    rw [hits_num _ hd hx ho,hits_num _ hd hx ho,← Rows.sum_add,← ae]
    apply nsum_congr
    intro u hu
    have b := ok u hu
    have c : cell x u = 1 - (cell o u + cell a u)%2 := by
      rw [show x = flip n (o ^^^ a) by rfl,off _ hu,xor_bit]
    change _ = cell (x ^^^ change n d a) u
    rw [change,xor_bit,and_bit,off _ hu]
    simp only [← bit_cell] at b c ⊢
    cases f : bit d u <;> cases g : bit x u <;> cases q : bit o u <;>
      simp [Site.outside,inside,fst,snd,g,q] at b c ⊢ <;> omega
  have before := partition fst D X O
  rw [fst_count,wx] at before
  have eq : hits (inside fst) D X O = hits (inside snd) D X O := by omega
  change donorTest i j l D X O = true
  simp [donorTest,valid,missing,wx,show weight O = l from (weight_num ho).trans ao,eq]

end MSSC.Edition2.Masks.Join
