import SerialTag32.PrintSteps

/-! The program emits an arbitrary table of k-bit words using O(2^k)
rows and leaves the input suffix unchanged. -/
namespace SerialTag32
namespace Lower
open Source
variable {k : Nat} {f : Bits → Bits} {out : Bits}

def collect (f : Bits → Bits) : Nat → Bits → Bits
  | 0, p => f p
  | j+1, p => collect f j (true::p) ++ collect f j (false::p)

/-- Iterate over j low bits. The higher bits p are least significant
first. Stop the induction at the carry into p, leaving p on stack B. -/
theorem block (table : Table k f) (j : Nat) (p a : Bits) (h : j+p.length=k)
    (tail : Run k f (.inc p.length true) (zeroes j ++ (collect f j p ++ a)) p out) :
    Run k f (.root []) ((zeroes j ++ p).reverse ++ a) [] out := by
  induction j generalizing p a with
  | zero =>
    have l : p.length = k := by omega
    change Run k f (.inc p.length true) (f p ++ a) p out at tail
    rw [l] at tail
    have step := dispatch table p.reverse [] a (by simp [l]) (by simpa using tail)
    exact step
  | succ j ih =>
    rw [collect,List.append_assoc,zeroes,List.replicate_succ,List.cons_append] at tail
    let a' := collect f j (false::p) ++ a
    have carry1 : Run k f (.inc (p.length+1) true)
        (zeroes j ++ (collect f j (true::p) ++ a')) (true::p) out :=
      carry true true p _ (by omega) tail
    have high := ih (true::p) a' (by simp;omega) carry1
    have eq : (zeroes j ++ true::p).reverse ++ a' =
        p.reverse ++ (true::(zeroes j ++ a')) := by simp [zeroes,List.append_assoc]
    rw [eq] at high
    have inc0 := restore p _ (by omega) high
    have carry0 : Run k f (.inc (p.length+1) true) (zeroes j ++ a') (false::p) out :=
      carry false true p _ (by omega) inc0
    have low := ih (false::p) a (by simp;omega) carry0
    rw [zeroes,List.replicate_succ',List.append_assoc,List.singleton_append]
    exact low

theorem printed (table : Table k f) (a : Bits) :
    Halts (printer k f) (Source.start a [] (rows k).length) (collect f k [] ++ a) [] := by
  let result := collect f k [] ++ a
  have tail : Run k f (.inc 0 true) (zeroes k ++ result) [] result :=
    go (contains_inc 0 true (by omega)) rfl (clean k (by omega) f result)
  have h := block table k [] a (by simp) tail
  rw [List.append_nil,zeroes,List.reverse_replicate] at h
  have z := setup k (Nat.le_refl k) a h
  unfold Run at z
  rw [start_index] at z
  exact z

theorem collect_eq (j : Nat) (p : Bits) (f g : Bits → Bits)
    (h : ∀ s : Bits, s.length = j → f (s ++ p) = g (s ++ p)) :
    collect f j p = collect g j p := by
  induction j generalizing p with
  | zero => exact h [] rfl
  | succ j ih =>
    have e (b : Bool) : collect f j (b::p) = collect g j (b::p) := by
      apply ih
      intro s l
      simpa using h (s ++ [b]) (by simp [l])
    rw [collect,collect,e,e]

theorem arbitrary (k j : Nat) (p w : Bits) (l : w.length = k * 2^j) :
    ∃ f, Table k f ∧ collect f j p = w := by
  induction j generalizing p w with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at l
    exact ⟨fun _ => w,fun _ _ => l,rfl⟩
  | succ j ih =>
    let n := k * 2^j
    have e : w.length = n+n := by unfold n; rw [l,Nat.pow_succ,← Nat.mul_assoc];omega
    obtain ⟨g,hg,a⟩ := ih (true::p) (w.take n)
      (by rw [List.length_take,e];exact Nat.min_eq_left (by omega))
    obtain ⟨f,hf,b⟩ := ih (false::p) (w.drop n)
      (by rw [List.length_drop,e,Nat.add_sub_cancel_left])
    let z := fun s : Bits => if s[j]? = some true then g s else f s
    refine ⟨z,?_,?_⟩
    · intro x hx;unfold z;split <;> first | exact hg _ hx | exact hf _ hx
    · have left : collect z j (true::p) = collect g j (true::p) := by
        apply collect_eq;intro s hs
        simp [z,hs]
      have right : collect z j (false::p) = collect f j (false::p) := by
        apply collect_eq;intro s hs
        simp [z,hs]
      rw [collect,left,right,a,b,List.take_append_drop]

theorem all_answers (k n : Nat) (w : Bits) (l : w.length = k*2^k + n) :
    ∃ i, i+1 ≤ 20*2^k ∧ ∃ (p : Program (i+1)) (u : Bits),
      u.length = n ∧ Halts p (Source.start u [] i) w [] := by
  obtain ⟨f,tf,h⟩ := arbitrary k k [] (w.take (k*2^k))
    (by rw [List.length_take,l];omega)
  refine ⟨_,rows_bound k,printer k f,w.drop (k*2^k),by rw [List.length_drop,l];omega,?_⟩
  have z := printed tf (w.drop (k*2^k))
  rw [h,List.take_append_drop] at z
  exact z

end Lower
end SerialTag32
