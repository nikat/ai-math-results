import MSSC.OrderCount

/-! Equal-key joins with duplicates. Emit payloads in positive,
nonpositive order. A stable radix sort lets the scan remember just
the positive payloads at the current key, in reverse arrival order. -/
namespace MSSC.RAM.Flow.OrderK

variable {xs ys zs : List Entry} {x y : Entry} {w k : Nat}

def tagsFirst (x y : Entry) : Prop := x.1 = y.1 → 0 < y.2 → 0 < x.2

def emitOrder (x y : Entry) : Prop := x.1 ≤ y.1 ∧ tagsFirst x y

theorem tags_append (pos : ∀ e ∈ xs, 0 < e.2) (neg : ∀ e ∈ ys, e.2 ≤ 0) :
    (xs ++ ys).Pairwise tagsFirst := by
  have all (l : List Entry) : l.Pairwise (fun _ _ => True) :=
    List.pairwise_iff_getElem.mpr (by intros; trivial)
  refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
  · exact (all xs).imp_of_mem (fun ha _ _ _ _ => pos _ ha)
  · apply (all ys).imp_of_mem
    intro a b _ hb _ _ h
    have := neg b hb
    omega
  · exact fun a ha _ _ _ _ => pos a ha

theorem tags_partition (h : xs.Pairwise tagsFirst) (D : Nat) :
    (partition D xs).Pairwise tagsFirst := by
  refine List.pairwise_append.mpr ⟨h.filter _,h.filter _,?_⟩
  intro a ha b hb he _
  have h₁ := (mem_select.mp ha).2
  have h₂ := (mem_select.mp hb).2
  rw [he] at h₁
  omega

theorem tags_arrange (h : xs.Pairwise tagsFirst) (w : Nat) :
    (arrange xs w).Pairwise tagsFirst := by
  induction w with
  | zero => exact h
  | succ w ih => exact tags_partition ih _

theorem arrange_emit_order (pos : ∀ e ∈ xs, 0 < e.2) (neg : ∀ e ∈ ys, e.2 ≤ 0)
    (bound : ∀ e ∈ xs ++ ys, e.1 < 2^w) :
    (arrange (xs ++ ys) w).Pairwise emitOrder :=
  (arrange_sorted bound).and (tags_arrange (tags_append pos neg) w)

abbrev Report := Int × Int

def positives (xs : List Entry) (k : Nat) : List Int :=
  ((xs.filter (fun e => decide (e.1 = k ∧ 0 < e.2))).map Prod.snd).reverse

def batchFor (ps : List Int) (x : Entry) : List Report :=
  if 0 < x.2 then [] else ps.map (fun a => (a,x.2))

def reports (xs : List Entry) : List Report :=
  xs.flatMap (fun x => batchFor (positives xs x.1) x)

theorem positives_length (xs : List Entry) (k : Nat) :
    (positives xs k).length = lefts xs k := by
  simp [positives,lefts,List.countP_eq_length_filter]

theorem positives_push (xs : List Entry) (x : Entry) (k : Nat) :
    positives (xs ++ [x]) k =
      if x.1 = k ∧ 0 < x.2 then x.2 :: positives xs k else positives xs k := by
  by_cases hit : x.1 = k ∧ 0 < x.2 <;> simp [positives,hit]

theorem positives_perm (h : xs.Perm ys) (k : Nat) :
    (positives xs k).Perm (positives ys k) :=
  (List.reverse_perm _).trans (((h.filter _).map Prod.snd).trans (List.reverse_perm _).symm)

theorem reports_perm (h : xs.Perm ys) : (reports xs).Perm (reports ys) := by
  unfold reports
  refine (h.flatMap_right (fun e => batchFor (positives xs e.1) e)).trans ?_
  suffices aux : ∀ l : List Entry,
      (l.flatMap (fun e => batchFor (positives xs e.1) e)).Perm
        (l.flatMap (fun e => batchFor (positives ys e.1) e)) from aux ys
  intro l
  induction l with
  | nil => exact .refl _
  | cons e l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    apply List.Perm.append _ ih
    unfold batchFor
    split
    · exact .refl _
    · exact (positives_perm h _).map _

private theorem length_cross (xs ys : List Entry) :
    (ys.flatMap (fun e => batchFor (positives xs e.1) e)).length =
      (xs.map fun e => if 0 < e.2 then rights ys e.1 else 0).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,List.length_append]
      have zero : batchFor (positives [] y.1) y = [] := by simp [positives,batchFor]
      rw [zero,ih,List.length_nil,Nat.zero_add]
      rfl
  | cons e xs ih =>
    have add (l : List Entry) :
        (l.flatMap (fun x => batchFor (positives (e::xs) x.1) x)).length =
          (if 0 < e.2 then rights l e.1 else 0) +
          (l.flatMap (fun x => batchFor (positives xs x.1) x)).length := by
      induction l with
      | nil => simp [rights]
      | cons y l tail =>
        have step : rights (y::l) e.1 = rights l e.1 + if y.1 = e.1 ∧ y.2 ≤ 0 then 1 else 0 := by
          simp [rights,List.countP_cons]
        rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,tail,step]
        have head : positives (e::xs) y.1 =
            positives xs y.1 ++ if e.1 = y.1 ∧ 0 < e.2 then [e.2] else [] := by
          by_cases hit : e.1 = y.1 ∧ 0 < e.2 <;> simp [positives,hit]
        rw [head]
        by_cases hp : 0 < e.2
        · by_cases hn : 0 < y.2
          · simp [batchFor,hn,show ¬ y.2 ≤ 0 by omega]
          · by_cases eq : e.1 = y.1
            · simp only [batchFor,hn,hp,eq,show y.2 ≤ 0 by omega,and_self,
                ↓reduceIte,List.length_map,List.length_append,List.length_cons,List.length_nil]
              omega
            · simp [eq,Ne.symm eq]
              omega
        · simp [hp]
    rw [add,ih,List.map_cons,List.sum_cons]

theorem reports_length (xs : List Entry) : (reports xs).length = pairCount xs :=
  length_cross xs xs

theorem reports_push (prior : ∀ e ∈ xs, tagsFirst e x) :
    reports (xs ++ [x]) = reports xs ++ batchFor (positives xs x.1) x := by
  have eq (e : Entry) (he : e ∈ xs) :
      batchFor (positives (xs ++ [x]) e.1) e = batchFor (positives xs e.1) e := by
    rw [positives_push]
    split
    · next hit => simp [batchFor,prior _ he hit.1.symm hit.2]
    · rfl
  have aux (l : List Entry) (sub : ∀ e ∈ l, e ∈ xs) :
      l.flatMap (fun e => batchFor (positives (xs ++ [x]) e.1) e) =
        l.flatMap (fun e => batchFor (positives xs e.1) e) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.flatMap_cons,List.flatMap_cons,eq e (sub e List.mem_cons_self),
        ih (fun e he => sub e (List.mem_cons_of_mem _ he))]
  rw [reports,reports,List.flatMap_append,aux xs (fun _ he => he),List.flatMap_cons,
    List.flatMap_nil,List.append_nil,positives_push]
  by_cases pos : 0 < x.2 <;> simp [batchFor,pos]

structure EmitState where
  lastKey : Nat
  stack : List Int
  output : List Report
  deriving Repr, DecidableEq

def startEmit : EmitState := ⟨0,[],[]⟩

def current (t : EmitState) (x : Entry) :=
  if x.1 = t.lastKey then t.stack else []

def emitStep (t : EmitState) (x : Entry) : EmitState :=
  let ps := current t x
  ⟨x.1, if 0 < x.2 then x.2 :: ps else ps, t.output ++ batchFor ps x⟩

structure Emitted (xs : List Entry) (t : EmitState) : Prop where
  sorted : ∀ e ∈ xs, e.1 ≤ t.lastKey
  saved : t.stack = positives xs t.lastKey
  exact : t.output = reports xs

theorem emitted_start : Emitted [] startEmit := ⟨(fun _ h => by cases h),rfl,rfl⟩

variable {t : EmitState}

theorem Emitted.current_eq (h : Emitted xs t) (next : t.lastKey ≤ x.1) :
    current t x = positives xs x.1 := by
  unfold current
  split
  · next eq => rw [eq,h.saved]
  · next ne =>
    have empty : xs.filter (fun e => decide (e.1 = x.1 ∧ 0 < e.2)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have := h.sorted e he
      simp [show e.1 ≠ x.1 by omega]
    rw [positives,empty]
    rfl

theorem Emitted.push (h : Emitted xs t) (next : t.lastKey ≤ x.1)
    (prior : ∀ e ∈ xs, tagsFirst e x) : Emitted (xs ++ [x]) (emitStep t x) := by
  constructor
  · intro e he
    change e.1 ≤ x.1
    rcases List.mem_append.mp he with old | last
    · exact Nat.le_trans (h.sorted _ old) next
    · rw [List.mem_singleton.mp last]
      exact Nat.le_refl _
  · simp [emitStep,h.current_eq next,positives_push]
  · simp only [emitStep,h.exact,h.current_eq next,reports_push prior]

theorem Emitted.bounds (h : Emitted xs t) :
    t.stack.length ≤ xs.length ∧ t.output.length = pairCount xs := by
  rw [h.saved,h.exact,positives_length,reports_length]
  exact ⟨List.countP_le_length,rfl⟩

theorem Emitted.fold (h : Emitted xs t) (next : ∀ e ∈ ys, t.lastKey ≤ e.1)
    (prior : ∀ a ∈ xs, ∀ b ∈ ys, tagsFirst a b) (order : ys.Pairwise emitOrder) :
    Emitted (xs ++ ys) (ys.foldl emitStep t) := by
  induction ys generalizing xs t with
  | nil => simpa using h
  | cons e ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    have step := h.push (next _ List.mem_cons_self) (fun _ ha => prior _ ha e List.mem_cons_self)
    have tags (a : Entry) (ha : a ∈ xs ++ [e]) (b : Entry) (hb : b ∈ ys) : tagsFirst a b := by
      rcases List.mem_append.mp ha with old | last
      · exact prior _ old b (List.mem_cons_of_mem _ hb)
      · rw [List.mem_singleton.mp last]
        exact (first b hb).2
    have result := ih step (fun b hb => (first _ hb).1) tags rest
    simpa using result

theorem emitted_sorted (order : xs.Pairwise emitOrder) :
    Emitted xs (xs.foldl emitStep startEmit) := by
  simpa using emitted_start.fold (fun _ _ => Nat.zero_le _) (by simp) order

theorem emit_arrange (pos : ∀ e ∈ xs, 0 < e.2) (neg : ∀ e ∈ ys, e.2 ≤ 0)
    (bound : ∀ e ∈ xs ++ ys, e.1 < 2^w) :
    let t := (arrange (xs ++ ys) w).foldl emitStep startEmit
    t.output.Perm (reports (xs ++ ys)) ∧ t.output.length = pairCount (xs ++ ys) := by
  have h := emitted_sorted (arrange_emit_order pos neg bound)
  have perm := arrange_perm (xs ++ ys) w
  dsimp only
  rw [h.exact,reports_length]
  exact ⟨reports_perm perm,pairCount_perm perm⟩

theorem mem_positives {p : Int} : p ∈ positives xs k ↔ (k,p) ∈ xs ∧ 0 < p := by
  rw [positives,List.mem_reverse,List.mem_map]
  constructor
  · intro h
    obtain ⟨⟨j,q⟩,hj,eq⟩ := h
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hj
    obtain ⟨a,b⟩ := of_decide_eq_true hit
    change j = k at a
    change q = p at eq
    subst j q
    exact ⟨mem,b⟩
  · rintro ⟨mem,pos⟩
    exact ⟨(k,p), List.mem_filter.mpr ⟨mem,decide_eq_true ⟨rfl,pos⟩⟩,rfl⟩

theorem reports_append (pos : ∀ e ∈ xs, 0 < e.2) (neg : ∀ e ∈ ys, e.2 ≤ 0) :
    reports (xs ++ ys) =
      ys.flatMap (fun e => (positives xs e.1).map (fun p => (p,e.2))) := by
  have first (l : List Entry) (ok : ∀ e ∈ l, 0 < e.2) :
      l.flatMap (fun e => batchFor (positives (xs ++ ys) e.1) e) = [] := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.flatMap_cons,ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))]
      simp [batchFor,ok _ List.mem_cons_self]
  have lookup (k : Nat) : positives (xs ++ ys) k = positives xs k := by
    have empty : ys.filter (fun e => decide (e.1 = k ∧ 0 < e.2)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simp [Int.not_lt.mpr (neg e he)]
    rw [positives,List.filter_append,empty,List.append_nil,positives]
  rw [reports,List.flatMap_append,first xs pos,List.nil_append]
  simp only [lookup]
  clear first lookup
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    have right := neg e List.mem_cons_self
    rw [batchFor,ite_eq_right (Int.not_lt.mpr right)]
    exact congrArg (List.append _) (ih (fun a ha => neg a (List.mem_cons_of_mem _ ha)))

end MSSC.RAM.Flow.OrderK
