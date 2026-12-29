import HeapBounds.Fifteen

/-! # Stable allocation of sevens to fifteens

The first run alternates types 0 and 3. The five residual runs use increasing
original array indices within each type. Pairing is by consecutive positions
in this single sequence, so a pair may span a run boundary. -/

namespace HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Seven Filter Finset
noncomputable section

namespace Allocation

variable {k : ℕ} (s : Sample k)

/-- Recover the ambient rank of a compressed seven-key input. -/
def ambient (i : Fin (2^k)) (h : i.val < 2^k / 8) (r : ℕ) : ℕ :=
  let e := block k i h
  if hr : r < 7 then (s (e ((compress e s).symm ⟨r,hr⟩))).val else 0

theorem ambient_input (i : Fin (2^k)) (h : i.val < 2^k / 8) (j : Fin 7) :
    ambient s i h (compress (block k i h) s j).val = (s (block k i h j)).val := by
  simp [ambient]

def liftTriple (f : ℕ → ℕ) (t : Triple) : Triple :=
  ⟨f t.root,f t.first,f t.other,t.known⟩

def liftBlock (f : ℕ → ℕ) (t : Block) : Block :=
  ⟨f t.root,liftTriple f t.first,liftTriple f t.other,t.known,t.comparisons⟩

/-- Run the seven-key procedure on compressed ranks and restore the actual
ranks for the comparisons with the partner and the free key. -/
def seven (i : Fin (2^k)) : Block :=
  if h : i.val < 2^k / 8 then
    liftBlock (ambient s i h) (build (array (compress (block k i h) s)))
  else build []

theorem seven_kind (i : Fin (2^k)) (h : i.val < 2^k / 8) :
    kind (seven s i) = kind (build (array (compress (block k i h) s))) := by
  rw [seven,dite_eq_left h]
  rfl

def bucket (j : ℕ) : List (Fin (2^k)) :=
  (List.finRange (2^k)).filter fun i =>
    decide (i.val < 2^k / 8) && (kind (seven s i) == j)

theorem bucket_nodup (j : ℕ) : (bucket s j).Nodup :=
  (List.nodup_finRange _).filter _

theorem bucket_length (j : ℕ) : (bucket s j).length = raw7 j k s := by
  rw [← List.toFinset_card_of_nodup (bucket_nodup s j),bucket,List.toFinset_filter,
    List.toFinset_finRange,card_filter,raw7]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < 2^k / 8
  · simp [hi,seven_kind s i hi]
  · simp [hi]

theorem raw_total :
    raw7 0 k s + raw7 1 k s + raw7 2 k s + raw7 3 k s + raw7 4 k s = 2^k / 8 := by
  have bound : 2^k / 8 < 2^k := by have := Nat.two_pow_pos k; omega
  have card : ∑ i : Fin (2^k), (if i.val < 2^k / 8 then 1 else 0 : ℕ) = 2^k / 8 := by
    rw [← card_filter]
    have e : (univ.filter fun i : Fin (2^k) => i.val < 2^k / 8) =
        Iio (⟨_,bound⟩ : Fin (2^k)) := by ext; simp [Fin.lt_def]
    rw [e,Fin.card_Iio]
  refine Eq.trans ?_ card
  simp only [raw7,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < 2^k / 8
  · simp only [dite_eq_left hi,ite_eq_left hi,beq_iff_eq]
    generalize build _ = t
    unfold kind
    cases t.known <;> cases t.first.known <;> cases t.other.known <;> decide
  · simp [hi]

theorem start_zero : start 0 k s = 2 * take03 k s := by simp [start]

theorem start_next (j : ℕ) : start (j+1) k s = start j k s + remainder j k s := by
  simp [start,sum_range_succ,add_assoc]

theorem start_mono : Monotone (fun j => start j k s) := by
  apply monotone_nat_of_le_succ
  intro j
  exact (Nat.le_add_right _ _).trans_eq (start_next s j).symm

theorem start_last : start 5 k s = 2^k / 8 := by
  have t := raw_total s
  have h0 : take03 k s ≤ raw7 0 k s := min_le_left _ _
  have h3 : take03 k s ≤ raw7 3 k s := (min_le_right _ _).trans (min_le_left _ _)
  norm_num [start,show 5 = 4+1 from rfl,Finset.sum_range_succ,remainder] at *
  omega

/-- A pair crossing a boundary must contain one of the four inner
boundaries at an odd position. Runs of length zero cause no extra pair. -/
theorem crossing_bound :
    let n := take03 k s + same 0 k s + same 1 k s + same 2 k s + same 3 k s + same 4 k s
    n ≤ 2^k / 16 ∧ 2^k / 16 ≤ n + 4 := by
  have bound (j : ℕ) :
      start j k s / 2 + same j k s ≤ start (j+1) k s / 2 ∧
      start (j+1) k s / 2 ≤ start j k s / 2 + same j k s + 1 := by
    rw [start_next, same, aligned]
    omega
  have v1 : start 1 k s / 2 = take03 k s + same 0 k s := by
    rw [start_next s 0, same, aligned, start_zero]
    omega
  have v2 := bound 1
  have v3 := bound 2
  have v4 := bound 3
  have v5 := bound 4
  have v6 := start_last s
  norm_num at v2 v3 v4 v5
  dsimp only
  omega

/-- Number already taken from a class for the alternating run. -/
def offset (j : ℕ) : ℕ := if j = 0 ∨ j = 3 then take03 k s else 0

theorem offset_eq (j : ℕ) : offset s j + remainder j k s = raw7 j k s := by
  have h0 : take03 k s ≤ raw7 0 k s := min_le_left _ _
  have h3 : take03 k s ≤ raw7 3 k s := (min_le_right _ _).trans (min_le_left _ _)
  unfold offset remainder
  split
  · rename_i h
    rcases h with rfl|rfl <;> omega
  · omega

/-- The residual run containing a position. -/
def run (x : ℕ) : ℕ :=
  if x < start 1 k s then 0 else if x < start 2 k s then 1 else
  if x < start 3 k s then 2 else if x < start 4 k s then 3 else 4

theorem run_spec {x : ℕ} (h : 2 * take03 k s ≤ x) (hx : x < 2^k / 8) :
    start (run s x) k s ≤ x ∧ x < start (run s x + 1) k s := by
  rw [← start_zero s] at h
  rw [← start_last s] at hx
  unfold run
  split_ifs <;> norm_num <;> omega

theorem run_eq {x j : ℕ} (lo : start j k s ≤ x) (hi : x < start (j+1) k s)
    (hj : j < 5) : run s x = j := by
  have a : start 0 k s ≤ x := (start_mono s (Nat.zero_le j)).trans lo
  rw [start_zero] at a
  have b : x < start 5 k s := hi.trans_le (start_mono s hj)
  rw [start_last] at b
  obtain ⟨u,v⟩ := run_spec s a b
  rcases lt_trichotomy (run s x) j with lt|eq|gt
  · exact (v.not_ge ((start_mono s lt).trans lo)).elim
  · exact eq
  · exact (hi.not_ge ((start_mono s gt).trans u)).elim

def address (x : ℕ) : ℕ × ℕ :=
  if x < 2 * take03 k s then (if x % 2 = 0 then 0 else 3,x / 2)
  else let j := run s x
       (j,offset s j + (x - start j k s))

def unaddress (a : ℕ × ℕ) : ℕ :=
  if a.2 < offset s a.1 then 2*a.2 + (if a.1 = 0 then 0 else 1)
  else start a.1 k s + (a.2 - offset s a.1)

theorem address_valid (x : ℕ) (hx : x < 2^k / 8) :
    (address s x).2 < raw7 (address s x).1 k s ∧ unaddress s (address s x) = x := by
  by_cases h : x < 2 * take03 k s
  · have h0 : take03 k s ≤ raw7 0 k s := min_le_left _ _
    have h3 : take03 k s ≤ raw7 3 k s := (min_le_right _ _).trans (min_le_left _ _)
    have low : x/2 < take03 k s := by omega
    by_cases e : x % 2 = 0 <;> simp [address,h,e,unaddress,offset,low] <;> omega
  · obtain ⟨l,u⟩ := run_spec s (le_of_not_gt h) hx
    rw [start_next] at u
    have a := offset_eq s (run s x)
    simp only [address,ite_eq_right h,unaddress]
    split <;> omega

/-- Slot x in the sorted schedule uses an actual original array block. -/
def source (x : ℕ) : Fin (2^k) :=
  let a := address s x
  if hr : a.2 < (bucket s a.1).length then (bucket s a.1).get ⟨a.2,hr⟩
  else ⟨0,Nat.two_pow_pos k⟩

theorem source_spec (x : ℕ) (hx : x < 2^k / 8) :
    (source s x).val < 2^k / 8 ∧ kind (seven s (source s x)) = (address s x).1 := by
  have hr := (address_valid s x hx).1
  rw [← bucket_length] at hr
  simp only [source,dite_eq_left hr]
  have m := List.get_mem (bucket s (address s x).1) ⟨_,hr⟩
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using (List.mem_filter.mp m).2

theorem source_injective {x y : ℕ} (hx : x < 2^k / 8) (hy : y < 2^k / 8)
    (eq : source s x = source s y) : x = y := by
  have h := (source_spec s x hx).2.symm.trans
    ((congrArg (fun i => kind (seven s i)) eq).trans (source_spec s y hy).2)
  obtain ⟨ax,bx⟩ := address_valid s x hx
  obtain ⟨ay,by'⟩ := address_valid s y hy
  rw [← bucket_length] at ax ay
  simp only [source,dite_eq_left ax,dite_eq_left ay] at eq
  have ord : (address s x).2 = (address s y).2 := by
    generalize address s x = a at ax eq h ⊢
    generalize address s y = b at ay eq h ⊢
    cases a with | mk j r =>
      cases b with | mk l q =>
        change j = l at h
        subst l
        exact congrArg Fin.val ((bucket_nodup s j).get_inj_iff.mp eq)
  exact bx.symm.trans ((congrArg (unaddress s) (Prod.ext h ord)).trans by')

def firstPair (j : ℕ) : ℕ := (start j k s + 1) / 2
def skipped (j : ℕ) : ℕ := if j = 2 then held k s else 0
def base (j : ℕ) : ℕ := firstPair s j + skipped s j
def amount (j : ℕ) : ℕ := same j k s - skipped s j

theorem skipped_le (j : ℕ) : skipped s j ≤ same j k s := by
  by_cases h : j = 2
  · subst j
    exact min_le_left _ _
  · simp [skipped,h]

theorem stop_eq (j : ℕ) :
    base s j + amount s j = firstPair s j + same j k s := by
  unfold base amount
  have := skipped_le s j
  omega

theorem first_pair_bounds (hk : 4 ≤ k) {j : ℕ} (hj : j < 5) :
    take03 k s ≤ firstPair s j ∧ firstPair s j + same j k s ≤ 2^k / 16 := by
  have l : start 0 k s ≤ start j k s := start_mono s (Nat.zero_le _)
  have u : start (j+1) k s ≤ start 5 k s := start_mono s hj
  rw [start_zero] at l
  rw [start_next,start_last] at u
  have mul : 2^k / 16 * 16 = 2^k := Nat.div_mul_cancel (pow_dvd_pow 2 hk)
  unfold firstPair same aligned
  omega

abbrev inside (j i : ℕ) : Prop := base s j ≤ i ∧ i < base s j + amount s j

theorem inside_run {j i : ℕ} (h : inside s j i) :
    start j k s ≤ 2*i ∧ 2*i+1 < start (j+1) k s := by
  unfold inside at h
  rw [stop_eq] at h
  unfold base firstPair same aligned at h
  rw [start_next]
  omega

theorem inside_unique {j l i : ℕ} (hj : j < 5) (hl : l < 5)
    (a : inside s j i) (b : inside s l i) : j = l := by
  obtain ⟨p,q⟩ := inside_run s a
  obtain ⟨r,t⟩ := inside_run s b
  exact (run_eq s p (by omega) hj).symm.trans (run_eq s r (by omega) hl)

theorem inside_bounds {j i : ℕ} (hj : j < 5) (a : inside s j i) :
    take03 k s ≤ i ∧ i < 2^k / 16 := by
  obtain ⟨l,h⟩ := inside_run s a
  have p : start 0 k s ≤ start j k s := start_mono s (Nat.zero_le _)
  have q : start (j+1) k s ≤ start 5 k s := start_mono s hj
  rw [start_zero] at p
  rw [start_last] at q
  omega

theorem inside_kind {j i : ℕ} (hj : j < 5) (a : inside s j i) :
    kind (seven s (source s (2*i))) = j ∧ kind (seven s (source s (2*i+1))) = j := by
  obtain ⟨l,h⟩ := inside_run s a
  obtain ⟨p,q⟩ := inside_bounds s hj a
  have v := run_eq s l (by omega) hj
  have w := run_eq (x := 2*i+1) s (by omega) h hj
  rw [(source_spec s _ (by omega : 2*i < 2^k/8)).2,
      (source_spec s _ (by omega : 2*i+1 < 2^k/8)).2]
  simp only [address,ite_eq_right (by omega : ¬ 2*i < 2*take03 k s),
    ite_eq_right (by omega : ¬ 2*i+1 < 2*take03 k s),v,w,and_self]

theorem take_bound : take03 k s ≤ 2^k / 16 := by
  have h : start 0 k s ≤ start 5 k s := start_mono s (by decide)
  rw [start_zero,start_last] at h
  omega

theorem prefix_kind {i : ℕ} (a : i < take03 k s) :
    kind (seven s (source s (2*i))) = 0 ∧ kind (seven s (source s (2*i+1))) = 3 := by
  have b := take_bound s
  rw [(source_spec s _ (by omega : 2*i < 2^k/8)).2,
      (source_spec s _ (by omega : 2*i+1 < 2^k/8)).2]
  simp [address,show 2*i < 2*take03 k s by omega,
    show 2*i+1 < 2*take03 k s by omega]

def row (i : ℕ) : Row :=
  ⟨value s (2^k / 16 + i - 1), seven s (source s (2*i)), seven s (source s (2*i+1))⟩

abbrev selected (i : ℕ) : Prop :=
  i < take03 k s ∨ ∃ j ∈ range 5, inside s j i

def rows : Rows := fun _ i s => if selected s i.val then some (row s i.val) else none

theorem pointwise (F : ℕ → ℕ → ℝ) (i : Fin (2^k)) :
    read rows (atType F) k i s =
      (if i.val < take03 k s then F 0 3 else 0) +
      ∑ j ∈ range 5, if inside s j i.val then F j j else 0 := by
  by_cases h : i.val < take03 k s
  · have e : selected s i.val := Or.inl h
    have z (j : ℕ) (hj : j ∈ range 5) :
        (if inside s j i.val then F j j else 0) = 0 :=
      ite_eq_right fun u => h.not_ge (inside_bounds s (mem_range.mp hj) u).1
    obtain ⟨u,v⟩ := prefix_kind s h
    rw [sum_eq_zero z]
    simp only [read,rows,ite_eq_left e,atType,row,index_marks,u,v,ite_eq_left h,add_zero]
  · by_cases h' : ∃ j ∈ range 5, inside s j i.val
    · have e : selected s i.val := Or.inr h'
      obtain ⟨j,hj,u⟩ := h'
      obtain ⟨a,b⟩ := inside_kind s (mem_range.mp hj) u
      rw [sum_eq_single_of_mem j hj]
      · simp only [read,rows,ite_eq_left e,atType,row,index_marks,a,b,ite_eq_right h,
          zero_add,ite_eq_left u]
      · intro l hl ne
        exact ite_eq_right fun t => ne (inside_unique s (mem_range.mp hl) (mem_range.mp hj) t u)
    · have e : ¬selected s i.val := fun t => h' (t.resolve_left h)
      rw [sum_eq_zero (fun j hj => ite_eq_right (fun t => h' ⟨j,hj,t⟩))]
      simp only [read,rows,ite_eq_right e,ite_eq_right h,zero_add]

theorem sum_window {M a n : ℕ} (ha : a+n < M) (r : ℝ) :
    (∑ i : Fin M, if a ≤ i.val ∧ i.val < a+n then r else 0) = r * n := by
  have hlo : a < M := by omega
  have e : (univ.filter fun i : Fin M => a ≤ i.val ∧ i.val < a+n) =
      Ico (⟨a,hlo⟩ : Fin M) (⟨a+n,ha⟩ : Fin M) := by
    ext i
    simp [Fin.le_def,Fin.lt_def]
  rw [← sum_filter,e,sum_const,Fin.card_Ico]
  simp [mul_comm]

theorem sum_prefix {M n : ℕ} (h : n < M) (r : ℝ) :
    (∑ i : Fin M, if i.val < n then r else 0) = r * n := by
  simpa using sum_window (a := 0) (n := n) (M := M) (by omega) r

theorem sum_counts (hk : 4 ≤ k) (F : ℕ → ℕ → ℝ) :
    (∑ i, read rows (atType F) k i s) =
      F 0 3 * take03 k s + F 0 0 * same 0 k s + F 1 1 * same 1 k s +
      F 2 2 * ((same 2 k s - held k s : ℕ) : ℝ) +
      F 3 3 * same 3 k s + F 4 4 * same 4 k s := by
  have u : 2^k / 16 < 2^k := by have := Nat.two_pow_pos k; omega
  have ht := (take_bound s).trans_lt u
  have part (j : ℕ) (hj : j ∈ range 5) :
      (∑ i : Fin (2^k), if inside s j i.val then F j j else 0) = F j j * amount s j := by
    apply sum_window
    rw [stop_eq]
    exact (first_pair_bounds s hk (mem_range.mp hj)).2.trans_lt u
  simp only [pointwise,sum_add_distrib]
  rw [sum_prefix ht,sum_comm,sum_congr rfl part]
  norm_num [sum_range_succ,amount,skipped]
  ring

/-- No extra distributional assumption is required for the census. -/
theorem census : Census rows := by
  filter_upwards [eventually_ge_atTop 4] with k hk
  intro s F
  exact sum_counts s hk F

/-- All nonheld pairs, including the ones that cross run boundaries. -/
abbrev ordinary (i : ℕ) : Prop :=
  i < 2^k / 16 ∧ ¬(firstPair s 2 ≤ i ∧ i < firstPair s 2 + held k s)

def allRows : Rows := fun _ i s => if ordinary s i.val then some (row s i.val) else none

theorem selected_ordinary (hk : 4 ≤ k) {i : ℕ} (hi : selected s i) :
    ordinary s i := by
  have b := (first_pair_bounds s hk (j := 2) (by decide)).1
  rcases hi with p | ⟨j,hj,u⟩
  · exact ⟨p.trans_le (take_bound s),by omega⟩
  · refine ⟨(inside_bounds s (mem_range.mp hj) u).2,?_⟩
    rintro ⟨l,h⟩
    have h₂ : held k s ≤ same 2 k s := min_le_left _ _
    obtain ⟨a,c⟩ := inside_run s u
    have e : start 2 k s ≤ 2*i ∧ 2*i+1 < start (2+1) k s := by
      rw [start_next s 2]
      unfold firstPair at l h
      unfold same aligned at h₂
      omega
    have eq := (run_eq s a (by omega) (mem_range.mp hj)).symm.trans
      (run_eq s e.1 (by omega) (by decide : 2 < 5))
    subst j
    have e' : firstPair s 2 + held k s ≤ i := u.1
    omega

theorem ordinary_total (hk : 4 ≤ k) :
    (∑ i, read allRows (atType fun _ _ => 1) k i s) =
      ((2^k / 16 : ℕ) : ℝ) - held k s := by
  have u : 2^k / 16 < 2^k := by have := Nat.two_pow_pos k; omega
  have hx := (first_pair_bounds s hk (j := 2) (by decide)).2
  have h₂ : held k s ≤ same 2 k s := min_le_left _ _
  have e (i : Fin (2^k)) :
      read allRows (atType fun _ _ => 1) k i s =
      (if i.val < 2^k / 16 then (1 : ℝ) else 0) -
      (if firstPair s 2 ≤ i.val ∧ i.val < firstPair s 2 + held k s then 1 else 0) := by
    simp only [read,allRows,ordinary,atType]
    split_ifs <;> first | norm_num; done | omega
  simp only [e,sum_sub_distrib]
  rw [sum_prefix u,sum_window (by omega)]
  simp

/-- Crossing pairs contribute at most four marked blocks, or 128 scaled
units before division by the dyadic normalization. -/
theorem extra {Z : ℕ → ℝ} (h : UnitTest Z) :
    ∀ᶠ k in atTop, ∀ s : Sample k,
      |value15 allRows Z k s - value15 rows Z k s| ≤ 128 / (2:ℝ)^k := by
  filter_upwards [eventually_ge_atTop 4] with k hk
  intro s
  let f : Test := fun a b p => Z (code a b p)
  let g := atType (fun _ _ => 1)
  have step (i : Fin (2^k)) :
      |32 * read allRows f k i s - 32 * read rows f k i s| ≤
        32 * (read allRows g k i s - read rows g k i s) := by
    by_cases a : selected s i.val
    · have b := selected_ordinary s hk a
      simp [read,rows,allRows,ite_eq_left a,ite_eq_left b]
    · by_cases b : ordinary s i.val
      · simp only [read,rows,allRows,ite_eq_left b,ite_eq_right a,f,g,atType,
          mul_zero,sub_zero]
        exact abs_le.mpr (by
          have z := h (code (marks (row s i.val).a) (marks (row s i.val).b)
            (observe (row s i.val).x (row s i.val).a (row s i.val).b))
          constructor <;> linarith)
      · simp [read,rows,allRows,a,b]
  rw [value15,value15,← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^k by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ => step i)).trans
  rw [← mul_sum,sum_sub_distrib]
  unfold g
  rw [ordinary_total s hk,sum_counts s hk]
  have he : held k s ≤ same 2 k s := min_le_left _ _
  rw [Nat.cast_sub he]
  have hcross : ((2^k / 16 : ℕ) : ℝ) ≤
      (take03 k s : ℝ) + same 0 k s + same 1 k s + same 2 k s + same 3 k s +
      same 4 k s + 4 := by exact_mod_cast (crossing_bound s).2
  linarith

def completeReady (fresh : Fresh rows) : Ready where
  total := value15 allRows (fun _ => 1)
  c13 := value15 allRows (hit 13)
  c18 := value15 allRows (hit 18)
  allStep := update rows census fresh _ (fun _ => ⟨zero_le_one,le_rfl⟩) _ 128
    (extra (fun _ => ⟨zero_le_one,le_rfl⟩))
  step13 := update rows census fresh _ (hit_unit 13) _ 128 (extra (hit_unit 13))
  step18 := update rows census fresh _ (hit_unit 18) _ 128 (extra (hit_unit 18))

end Allocation
end
end HeapBounds.Inventory.Lower.Fifteen

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.source_injective
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.crossing_bound
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.census
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.extra
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.completeReady
