import MSSC.MountLinked

/-! A structural key is indivisible. After each key we flush the
accumulator if it contains at least one report and at least as many
reports as there are positive labels. The last pass is unconditional. -/
namespace MSSC.RAM.Flow.ChunkK
open OrderK

variable (L : Nat)

def buffer : List Report → List (List Report) → List (List Report) × List Report
  | acc, [] => ([],acc)
  | acc, z::zs =>
    if max 1 L ≤ (acc++z).length then
      let later := buffer [] zs
      ((acc++z) :: later.1,later.2)
    else buffer (acc++z) zs

variable (acc : List Report) (zs : List (List Report))

def batchesFrom :=
  let b := buffer L acc zs
  b.1 ++ [b.2]

def batches := batchesFrom L [] zs

theorem buffer_append (ys : List (List Report)) :
    buffer L acc (zs++ys) =
      ((buffer L acc zs).1 ++ (buffer L (buffer L acc zs).2 ys).1,
        (buffer L (buffer L acc zs).2 ys).2) := by
  induction zs generalizing acc with
  | nil => simp only [List.nil_append,buffer]
  | cons z zs ih =>
    rw [List.cons_append,buffer,buffer]
    split
    · rw [ih []]
      rfl
    · exact ih _

theorem buffer_push (z : List Report) :
    let b := buffer L acc zs
    let next := b.2 ++ z
    buffer L acc (zs++[z]) =
      if max 1 L ≤ next.length then (b.1++[next],[]) else (b.1,next) := by
  rw [buffer_append]
  dsimp only
  rw [buffer]
  split <;> simp only [buffer,List.append_nil]

theorem batchesFrom_append (ys : List (List Report)) :
    batchesFrom L acc (zs++ys) =
      (buffer L acc zs).1 ++ batchesFrom L (buffer L acc zs).2 ys := by
  simp only [batchesFrom,buffer_append,List.append_assoc]

theorem batches_append (ys : List (List Report)) :
    batches L (zs++ys) =
      (buffer L [] zs).1 ++ batchesFrom L (buffer L [] zs).2 ys :=
  batchesFrom_append L [] zs ys

theorem batchesFrom_nil : batchesFrom L acc [] = [acc] := rfl

theorem batchesFrom_cons (z : List Report) :
    batchesFrom L acc (z::zs) =
      if max 1 L ≤ (acc++z).length then
        (acc++z) :: batchesFrom L [] zs
      else batchesFrom L (acc++z) zs := by
  unfold batchesFrom
  rw [buffer]
  split <;> rfl

theorem batchesFrom_flatten : (batchesFrom L acc zs).flatten = acc ++ zs.flatten := by
  induction zs generalizing acc with
  | nil => simp [batchesFrom_nil]
  | cons z zs ih =>
    rw [batchesFrom_cons]
    split <;> simp only [List.flatten_cons,ih,List.nil_append,List.append_assoc]

theorem batches_flatten : (batches L zs).flatten = zs.flatten :=
  batchesFrom_flatten L [] zs

theorem buffer_flatten :
    (buffer L acc zs).1.flatten ++ (buffer L acc zs).2 = acc ++ zs.flatten := by
  simpa only [batchesFrom,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    using batchesFrom_flatten L acc zs

theorem buffer_small (low : acc.length < max 1 L) :
    (buffer L acc zs).2.length < max 1 L := by
  induction zs generalizing acc with
  | nil => exact low
  | cons z zs ih =>
    rw [buffer]
    split
    · exact ih [] (by rw [List.length_nil]; omega)
    · exact ih _ (by omega)

theorem buffer_full :
    ∀ c ∈ (buffer L acc zs).1, max 1 L ≤ c.length := by
  induction zs generalizing acc with
  | nil => simp [buffer]
  | cons z zs ih =>
    rw [buffer]
    split
    next h =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | tail
      · exact h
      · exact ih [] c tail
    next => exact ih _

theorem batchesFrom_bound {n : Nat} (low : acc.length < max 1 L)
    (fit : ∀ z ∈ zs, z.length ≤ 2^n) :
    ∀ c ∈ batchesFrom L acc zs, c.length ≤ L+2^n := by
  induction zs generalizing acc with
  | nil =>
    intro c hc
    rw [batchesFrom_nil,List.mem_singleton] at hc
    subst c
    have := Nat.two_pow_pos n
    omega
  | cons z zs ih =>
    have head := fit z List.mem_cons_self
    have tail (y) (hy : y ∈ zs) := fit y (List.mem_cons_of_mem _ hy)
    rw [batchesFrom_cons]
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · rw [List.length_append]
        omega
      · exact ih [] (by rw [List.length_nil]; omega) tail c h
    · exact ih _ (by omega) tail

theorem batches_bound {n : Nat} (fit : ∀ z ∈ zs, z.length ≤ 2^n) :
    ∀ c ∈ batches L zs, c.length ≤ L+2^n :=
  batchesFrom_bound L [] zs (by rw [List.length_nil]; omega) fit

theorem batchesFrom_count :
    (batchesFrom L acc zs).length * max 1 L ≤
      acc.length + zs.flatten.length + max 1 L := by
  induction zs generalizing acc with
  | nil =>
    rw [batchesFrom_nil,List.length_singleton,Nat.one_mul]
    exact Nat.le_add_left ..
  | cons z zs ih =>
    rw [batchesFrom_cons,List.flatten_cons,List.length_append,List.length_append]
    split
    next h =>
      have step := ih []
      rw [List.length_nil] at step
      rw [List.length_cons,Nat.succ_mul]
      omega
    next =>
      have step := ih (acc++z)
      rw [List.length_append] at step
      omega

theorem batches_count :
    (batches L zs).length * L ≤ zs.flatten.length+L ∧
    (batches L zs).length ≤ zs.flatten.length+1 := by
  have h := batchesFrom_count L [] zs
  rw [List.length_nil,Nat.zero_add,←batches] at h
  rcases Nat.eq_zero_or_pos L with rfl | pos
  · simpa using h
  · rw [Nat.max_eq_right pos] at h
    by_cases e : (batches L zs).length = 0
    · exact ⟨h,by omega⟩
    obtain ⟨u,he⟩ := Nat.exists_eq_succ_of_ne_zero e
    rw [he,Nat.succ_mul] at h
    have small := Nat.le_mul_of_pos_right u pos
    rw [he,Nat.succ_mul]
    exact ⟨h,by omega⟩

end MSSC.RAM.Flow.ChunkK
