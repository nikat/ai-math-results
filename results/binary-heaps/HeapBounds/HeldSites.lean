import HeapBounds.HeldCut

/-!
# Reading actual allocation rows as marked comparison programs

Each active pair of slots points to two distinct source blocks and an
unused parent position. The label inputs below are precisely those
physical positions. The order statistic used for allocation is derived
from their comparison programs.
-/
namespace HeapBounds.HeldSites
open HeapBounds.Seven HeapBounds.OrdinaryFifteen HeapBounds.EarlyProgram
open HeapBounds.MarkedBuild HeapBounds.Inventory HeapBounds.Inventory.Lower
open HeapBounds.Inventory.Lower.Fifteen HeapBounds.Inventory.Lower.Fifteen.Allocation
noncomputable section

variable {k : ℕ} (s : Sample k) {i : ℕ}

def sevenAt (e : Fin 15 ↪ Fin (2^k-1)) (u : Fin 7 ↪ Fin 15) : SevenInput :=
  ⟨e (u 0),e (u 1),e (u 2),e (u 3),e (u 4),e (u 5),e (u 6)⟩

theorem sevenAt_view (e : Fin 15 ↪ Fin (2^k-1)) (u : Fin 7 ↪ Fin 15)
    (j : Fin (2^k)) (hj : j.val < 2^k / 8) (he : ∀ a, e (u a) = block k j hj a) :
    (sevenAt e u).view (value s) = seven s j := by
  rw [seven_local s e u j hj he,ambient_seven,lift_seven (expand_strict e s)]
  have eq (i : Fin (2^k-1)) : value s i.val = (s i).val := by
    rw [value,dite_eq_left i.isLt]
  simp only [expand_input,sevenAt,SevenInput.view,eq]

def pairSite (hi : i < 2^k / 16) : Fin 15 ↪ Fin (2^k-1) :=
  let x := source s (2*i)
  let y := source s (2*i+1)
  have a : 2*i < 2^k/8 := by omega
  have b : 2*i+1 < 2^k/8 := by omega
  have d : x ≠ y := fun e => by have := source_injective s a b e; omega
  sites hi (source_spec s _ a).1 (source_spec s _ b).1 d

def fromRow (hi : i < 2^k / 16) : ReadyInput :=
  let e := pairSite s hi
  ⟨e 0,sevenAt e left7,sevenAt e right7⟩

theorem row_values (hi : i < 2^k / 16) :
    value s (fromRow s hi).x = (Allocation.row s i).x ∧
    (fromRow s hi).a.view (value s) = (Allocation.row s i).a ∧
    (fromRow s hi).b.view (value s) = (Allocation.row s i).b := by
  have a : 2*i < 2^k/8 := by omega
  have b : 2*i+1 < 2^k/8 := by omega
  have d : source s (2*i) ≠ source s (2*i+1) :=
    fun e => by have := source_injective s a b e; omega
  have u := (source_spec s _ a).1
  have v := (source_spec s _ b).1
  exact ⟨rfl,sevenAt_view s (pairSite s hi) left7 _ u (sites_left hi u v d),
    sevenAt_view s (pairSite s hi) right7 _ v (sites_right hi u v d)⟩

/-- The held positions are the prefix omitted from the ordinary run
of type two. They cannot be crossing pairs. -/
def Reserved (i : ℕ) := firstPair s 2 ≤ i ∧ i < firstPair s 2 + held k s

theorem reserved_types (hk : 4 ≤ k) (reserved : Reserved s i) :
    i < 2^k / 16 ∧ kind (Allocation.row s i).a = 2 ∧ kind (Allocation.row s i).b = 2 := by
  obtain ⟨l,r⟩ := first_pair_bounds s hk (by decide : 2 < 5)
  have h : held k s ≤ same 2 k s := min_le_left _ _
  unfold Reserved at reserved
  have p : take03 k s ≤ i := by omega
  have q : i < 2^k / 16 := by omega
  have inside : start 2 k s ≤ 2*i ∧ 2*i+1 < start (2+1) k s := by
    rw [start_next s 2]
    unfold firstPair at reserved
    unfold same aligned at h
    omega
  have t := run_eq s inside.1 (by omega) (by decide : 2 < 5)
  have u := run_eq (x := 2*i+1) s (by omega) inside.2 (by decide : 2 < 5)
  refine ⟨q,?_⟩
  simp only [Allocation.row,(source_spec s _ (by omega : 2*i < 2^k/8)).2,
    (source_spec s _ (by omega : 2*i+1 < 2^k/8)).2,address,
    ite_eq_right (by omega : ¬ 2*i < 2*take03 k s),
    ite_eq_right (by omega : ¬ 2*i+1 < 2*take03 k s),t,u,and_self]

theorem held_execution (hk : 4 ≤ k) (reserved : Reserved s i) :
    let a := fromRow s (reserved_types s hk reserved).1
    ∃ d l, Executes (orientTwo a.a a.b) (value s) l d ∧ Oriented d l ∧
      kind d.win = 2 ∧ kind d.alt = 2 := by
  obtain ⟨hi,u,w⟩ := reserved_types s hk reserved
  let a := fromRow s hi
  obtain ⟨d,l,f,t,_,p⟩ := orientTwo_build a.a a.b (value s)
  obtain ⟨_,e,g⟩ := row_values s hi
  have types (j : ℕ) (h : j ∈ [kind d.win,kind d.alt]) : j = 2 := by
    simpa [a,e,g,u,w] using p.mem_iff.mp h
  exact ⟨d,l,f,t,types _ List.mem_cons_self,types _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem evaluate7 (v : Val) (a : SevenInput) (f : Block → Prog) :
    ∃ z, liftBlock v z = a.view v ∧ (a.make f).run v = (f z).run v ∧
      (a.make f).cost v = z.comparisons + (f z).cost v :=
  fill7_spec a.x a.a a.b a.i a.j a.s a.t f v

/-- Recover the value-level code and exact total charge from a run of
the program that keeps the labels and marks. -/
theorem read_ready {v : Val} {a : ReadyInput} {r : MarkedBuild.Ready} {l : Log}
    (exec : Executes a.make v l r) :
    r.code = OrdinaryFifteen.tag (v a.x) (a.a.view v) (a.b.view v) ∧
      l.length = total (v a.x) (a.a.view v) (a.b.view v) := by
  let k : OrdinaryFifteen.Sink := fun c _ => .pure (leaf c)
  let next := fun (r : MarkedBuild.Ready) => k r.code r.tree
  let g := fun b c => fillReady a.x b c next
  obtain ⟨b,eb,rb,cb⟩ := evaluate7 v a.a (fun b => a.b.make (g b))
  obtain ⟨c,ec,rc,cc⟩ := evaluate7 v a.b (g b)
  obtain ⟨t,_,rt,ct⟩ := fill15_spec a.x b c k v
  have eq : g b c = fill15 a.x b c k := coarsen a.x b c k
  have h := exec.out next
  have z := exec.cost next
  change (a.a.make (fun b => a.b.make (g b))).run v = _ at h
  change (a.a.make (fun b => a.b.make (g b))).cost v = _ at z
  rw [rb,rc,eq,rt] at h
  rw [cb,cc,eq,ct] at z
  rw [← eb,← ec]
  constructor
  · simpa [next,k,Prog.run,leaf] using h.symm
  · simp only [next,k,Prog.cost,add_zero] at z
    rw [← z,total,Nat.add_assoc]
    rfl

theorem ordinary_execution (active : Allocation.ordinary s i) :
    ∃ r h, Executes (fromRow s active.1).make (value s) h r ∧ Finished r h ∧
      r.code = OrdinaryFifteen.tag (Allocation.row s i).x
        (Allocation.row s i).a (Allocation.row s i).b ∧
      h.length = total (Allocation.row s i).x (Allocation.row s i).a (Allocation.row s i).b := by
  obtain ⟨r,h,e,f,_⟩ := (fromRow s active.1).build (value s)
  have p := read_ready e
  obtain ⟨x,a,b⟩ := row_values s active.1
  rw [x,a,b] at p
  exact ⟨r,h,e,f,p⟩

variable {j y : ℕ}

theorem pair_range (hi : i < 2^k/16) (u : Fin 15) :
    pairSite s hi u = freeSite hi ∨
    ∃ a, (a = 2*i ∨ a = 2*i+1) ∧ ∃ (ha : (source s a).val < 2^k/8) (v : Fin 7),
      pairSite s hi u = block k (source s a) ha v := by
  have h : pairSite s hi u ∈ Set.range (pairSite s hi) := ⟨u,rfl⟩
  unfold pairSite at h
  dsimp only at h
  rcases mem_sites.mp h with h|⟨v,h⟩|⟨v,h⟩
  · exact .inl h
  · exact .inr ⟨_,.inl rfl,(source_spec s _ (by omega : 2*i < 2^k/8)).1,v,h.symm⟩
  · exact .inr ⟨_,.inr rfl,(source_spec s _ (by omega : 2*i+1 < 2^k/8)).1,v,h.symm⟩

theorem pair_disjoint (hi : i < 2^k/16) (hj : j < 2^k/16) (ne : i ≠ j)
    (u v : Fin 15) : pairSite s hi u ≠ pairSite s hj v := by
  intro eq
  rcases pair_range s hi u with e|⟨a,ha,pa,x,e⟩ <;>
    rcases pair_range s hj v with f|⟨b,hb,pb,z,f⟩ <;> rw [e,f] at eq
  · exact freeSite_ne hi hj ne eq
  · exact freeSite_ne_block hi pb z eq
  · exact freeSite_ne_block hj pa x eq.symm
  · have diff : source s a ≠ source s b := by
      intro h
      have := source_injective s (x := a) (y := b) (by omega) (by omega) h
      omega
    exact block_disjoint pa pb diff x z eq

def lastKey (hy : y < 2^k/32) : Fin (2^k-1) := ⟨2^k/32+y-1,by omega⟩

theorem last_distinct (hi : i < 2^k/16) (hy : y < 2^k/32)
    (u : Fin 15) : lastKey hy ≠ pairSite s hi u := by
  intro eq
  rcases pair_range s hi u with e|⟨a,_,pa,x,e⟩ <;> rw [e] at eq
  · have h := congrArg Fin.val eq
    simp only [lastKey,freeSite] at h
    omega
  · have h : 2^k/32+y-1 = position (2^k/8) (source s a).val x.val := congrArg Fin.val eq
    unfold position at h
    split_ifs at h <;> omega

/-- Physical embedding of a matched pair. No assumption about the
distance between source rows is needed. -/
def matchSite (hi : i < 2^k/16) (hj : j < 2^k/16) (ne : i ≠ j)
    (hy : y < 2^k/32) : Fin 31 ↪ Fin (2^k-1) where
  toFun a := if a.val = 0 then lastKey hy
    else if h : a.val < 16 then pairSite s hi ⟨a.val-1,by omega⟩
    else pairSite s hj ⟨a.val-16,by omega⟩
  inj' := by
    intro a b eq
    apply Fin.ext
    dsimp only at eq
    split_ifs at eq
    · omega
    · exact (last_distinct s hi hy _ eq).elim
    · exact (last_distinct s hj hy _ eq).elim
    · exact (last_distinct s hi hy _ eq.symm).elim
    · have h : a.val-1 = b.val-1 := congrArg Fin.val ((pairSite s hi).injective eq)
      omega
    · exact (pair_disjoint s hi hj ne _ _ eq).elim
    · exact (last_distinct s hj hy _ eq.symm).elim
    · exact (pair_disjoint s hi hj ne _ _ eq.symm).elim
    · have h : a.val-16 = b.val-16 := congrArg Fin.val ((pairSite s hj).injective eq)
      omega

theorem reserved_ne_ordinary (u : Reserved s i) (v : Allocation.ordinary s j) : i ≠ j :=
  fun e => v.2 (e ▸ u)

/-- Canonical local numbering before placing the 31 labels. -/
def local31 : Inventory31 :=
  ⟨1,0,⟨2,3,4,5,6,7,8⟩,⟨9,10,11,12,13,14,15⟩,
    ⟨16,⟨17,18,19,20,21,22,23⟩,⟨24,25,26,27,28,29,30⟩⟩⟩

theorem local_labels : local31.labels.Perm (List.range 31) := by decide +kernel

/-- Inverse rank compression for the 31 selected coordinates. -/
def expand31 (e : Fin 31 ↪ Fin (2^k-1)) (r : ℕ) : ℕ :=
  if hr : r < 31 then (s (e ((compress e s).symm ⟨r,hr⟩))).val else 2^k + r

theorem expand31_strict (e : Fin 31 ↪ Fin (2^k-1)) : StrictMono (expand31 s e) := by
  intro x y h
  unfold expand31
  split_ifs with hx hy
  · apply Nat.lt_of_not_ge
    intro hge
    have eq := (compress_le e s ((compress e s).symm ⟨y,hy⟩)
      ((compress e s).symm ⟨x,hx⟩)).mpr hge
    simp only [Equiv.apply_symm_apply,Fin.le_def] at eq
    exact h.not_ge eq
  · have := (s (e ((compress e s).symm ⟨x,hx⟩))).isLt
    omega
  · omega
  · omega

theorem expand31_input (e : Fin 31 ↪ Fin (2^k-1)) (a : ℕ) (ha : a < 31) :
    expand31 s e (value (compress e s) a) = value s (e ⟨a,ha⟩).val := by
  rw [value,dite_eq_left ha,value,dite_eq_left (e ⟨a,ha⟩).isLt]
  simp [expand31]

theorem held_match (hk : 4 ≤ k) (hi : Reserved s i) (hj : Allocation.ordinary s j)
    (hy : y < 2^k/32) :
    let e := matchSite s (reserved_types s hk hi).1 hj.1 (reserved_ne_ordinary s hi hj) hy
    local31.picked (value (compress e s)) := by
  obtain ⟨u,t1,t2⟩ := reserved_types s hk hi
  let e := matchSite s u hj.1 (reserved_ne_ordinary s hi hj) hy
  let w := value (compress e s)
  have get (b : SevenInput)
      (h1 : b.x < 31) (h2 : b.a < 31) (h3 : b.b < 31)
      (h4 : b.i < 31) (h5 : b.j < 31) (h6 : b.s < 31) (h7 : b.t < 31) :
      liftBlock (expand31 s e) (b.view w) =
        build [value s (e ⟨b.x,h1⟩),value s (e ⟨b.a,h2⟩),value s (e ⟨b.b,h3⟩),
          value s (e ⟨b.i,h4⟩), value s (e ⟨b.j,h5⟩), value s (e ⟨b.s,h6⟩),
          value s (e ⟨b.t,h7⟩)] := by
    rw [SevenInput.view,lift_seven (expand31_strict s e)]
    unfold w
    rw [expand31_input s e _ h1,expand31_input s e _ h2,expand31_input s e _ h3,
      expand31_input s e _ h4,expand31_input s e _ h5,expand31_input s e _ h6,
      expand31_input s e _ h7]
  have a : liftBlock (expand31 s e) (local31.a.view w) = (fromRow s u).a.view (value s) :=
    get local31.a (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have b : liftBlock (expand31 s e) (local31.b.view w) = (fromRow s u).b.view (value s) :=
    get local31.b (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  obtain ⟨_,l,r⟩ := row_values s u
  exact ⟨(congrArg kind (a.trans l)).trans t1,(congrArg kind (b.trans r)).trans t2⟩

/-- The actual scheduled pair, viewed in its 31 relative ranks, reaches
a held cut with both sevens of type two. The expectation is over the
local rank assignments consistent with that exact cut. -/
theorem matched_gain (hk : 4 ≤ k) (hi : Reserved s i) (hj : Allocation.ordinary s j)
    (hy : y < 2^k/32) (next : HeldVisit.Heap → Prog) :
    let e := matchSite s (reserved_types s hk hi).1 hj.1 (reserved_ne_ordinary s hi hj) hy
    let p := HeldVisit.program local31 next
    ∃ z h, Executes local31.make (value (compress e s)) h z ∧ Prepared z h ∧
      kind z.held.win = 2 ∧ kind z.held.alt = 2 ∧ Shuffle.Seen 31 p h ∧
      (∀ τ ∈ Shuffle.paths 31 p h, (HeldVisit.ordinaryOrder z next).run (value τ) =
        (HeldVisit.earlyOrder z next).run (value τ)) ∧
      (∑ τ ∈ Shuffle.paths 31 p h, (((HeldVisit.ordinaryOrder z next).cost (value τ) : ℝ)
        - (HeldVisit.earlyOrder z next).cost (value τ))) /
        (Shuffle.paths 31 p h).card = 1/58 := by
  let e := matchSite s (reserved_types s hk hi).1 hj.1 (reserved_ne_ordinary s hi hj) hy
  obtain ⟨z,h,x,t,g,seen,out,avg⟩ :=
    stage_gain local31 local_labels (compress e s) (fun z => HeldVisit.attach z next)
  obtain ⟨a,b⟩ := g (held_match s hk hi hj hy)
  exact ⟨z,h,x,t,a,b,seen,out,avg⟩

end
end HeapBounds.HeldSites

#print axioms HeapBounds.HeldSites.held_execution
#print axioms HeapBounds.HeldSites.ordinary_execution
#print axioms HeapBounds.HeldSites.matchSite
#print axioms HeapBounds.HeldSites.local_labels
#print axioms HeapBounds.HeldSites.held_match
#print axioms HeapBounds.HeldSites.matched_gain
