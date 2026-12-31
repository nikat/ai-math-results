import MSSC.PackGaussBuild

/-! Uniform indexing of fibers, canonical preimages and cosets of
a packed binary matrix. The only input size conditions on matrix
dimensions are polynomial bounds on the row and column counts. -/
namespace MSSC.Edition2.Gauss

variable {I : Type} {S : Scope I} {w e t c k y : I → Nat}
variable (width : Reads S w) (bits : Reads S e) (count : Reads S t)
  (W : Poly S.n w) (T : Poly S.n t)
include width bits count W T

theorem read_rank : Reads S (fun x => rank (w x) (e x) (t x)) :=
  read_size width (read_book width bits count W T) count W T

theorem read_scale : Reads S (fun x => 2^rank (w x) (e x) (t x)) :=
  (Reads.const _ 2).power (read_rank width bits count W T)
    (W.le fun _ => rank_width ..)

theorem read_coord (value : Reads S y) (hy : ∀ x, y x < 2^w x) :
    Reads S (fun x => coord (w x) (e x) (t x) (y x)) :=
  (read_apply width (read_book width bits count W T) count W T value hy).mod
    (read_scale width bits count W T)

theorem read_coset (value : Reads S y) (hy : ∀ x, y x < 2^w x) :
    Reads S (fun x => coset (w x) (e x) (t x) (y x)) :=
  (read_apply width (read_book width bits count W T) count W T value hy).div
    (read_scale width bits count W T)

theorem read_lift (key : Reads S k) :
    Reads S (fun x => lift (w x) (e x) (t x) (k x)) :=
  read_embed width (read_book width bits count W T) count W T key

theorem read_word (classIdx : Reads S c) (key : Reads S k)
    (hc : ∀ x, c x < 2^(w x-rank (w x) (e x) (t x)))
    (hk : ∀ x, k x < 2^rank (w x) (e x) (t x)) :
    Reads S (fun x => word (w x) (e x) (t x) (c x) (k x)) := by
  have pair := ((read_scale width bits count W T).mul classIdx).add key
  apply read_undo width (read_book width bits count W T) count W T pair
  intro x
  have h := code_lt (e x) (t x) (word_lt (hc x) (hk x))
  rwa [word,code_decode] at h

end MSSC.Edition2.Gauss
