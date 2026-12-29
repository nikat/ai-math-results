import HeapBounds.EdgeMarginals

/-! The two dependent sources have ten terminal prices in total.
All their references belong to the other eight sources. -/
namespace HeapBounds.Truncation.Concrete.Count.Unique.Short
open Boundary TermCheck.PrefixData TermCheck.Payload Execute
noncomputable section
set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
set_option Elab.async false

def free (e : Demand) := decide (e.source ≠ .oriented ∧ e.source ≠ .safe)
def independent := base.filter free

def omitted : List Demand := [
  ⟨.safe,[.L],⟨7303479959866859,903293923770000⟩⟩,
  ⟨.safe,[.L,.L],⟨535454600187379643,37938344798340000⟩⟩,
  ⟨.oriented,[.L],⟨147185983996958845,20154213407553624⟩⟩,
  ⟨.oriented,[],⟨22817444379067,13329506221927⟩⟩,
  ⟨.oriented,[.H],⟨159920936947459,15233721396488⟩⟩,
  ⟨.oriented,[.H,.H],⟨251323265326387,15233721396488⟩⟩,
  ⟨.safe,[.H],⟨54357137033361,4779332930000⟩⟩,
  ⟨.safe,[.H,.H],⟨83033659403361,4779332930000⟩⟩,
  ⟨.safe,[.L,.H],⟨31207158930004303,1806587847540000⟩⟩,
  ⟨.safe,[.L,.H,.H],⟨42046793072404303,1806587847540000⟩⟩]
def refs : List Demand := [
  ⟨.low,[],⟨22817444379067,13329506221927⟩⟩,
  ⟨.low,[.L],⟨167340197404512469,20154213407553624⟩⟩,
  ⟨.low,[.L,.L],⟨9351813221175974183,634857722337939156⟩⟩,
  ⟨.nine,[.L],⟨27344711024879797,3334228224333720⟩⟩,
  ⟨.nine,[.L,.L],⟨1837675331695132151,126033826879814616⟩⟩,
  ⟨.low,[.H],⟨175154658343947,15233721396488⟩⟩,
  ⟨.low,[.H,.H],⟨266556986722875,15233721396488⟩⟩,
  ⟨.low,[.L,.H],⟨3663650272863533,205655238852588⟩⟩,
  ⟨.low,[.L,.H,.H],⟨4897581705979061,205655238852588⟩⟩,
  ⟨.nine,[.H],⟨1818464113604049,158772772587320⟩⟩,
  ⟨.nine,[.H,.H],⟨2771100749127969,158772772587320⟩⟩,
  ⟨.nine,[.L,.H],⟨35462369396560333,2000536934600232⟩⟩,
  ⟨.nine,[.L,.H,.H],⟨47465591004161725,2000536934600232⟩⟩,
  ⟨.pool,[.H],⟨99072545717272337,8713219328991232⟩⟩,
  ⟨.pool,[.L],⟨39920509186185195653,4940395359538028544⟩⟩,
  ⟨.pool,[.H,.H],⟨151352845672469729,8713219328991232⟩⟩,
  ⟨.pool,[.L,.H],⟨170540225003555574523,9880790719076057088⟩⟩,
  ⟨.pool,[.L,.L],⟨8775906846721507959637,622489815301791596544⟩⟩,
  ⟨.pool,[.L,.H,.H],⟨20893233774048810641,898253701734187008⟩⟩]

theorem counts_free :
    independent.length = 50 ∧ base.filter (fun e => !free e) = omitted ∧
      refs.all (fun e => independent.contains e) = true := by decide +kernel

theorem read (q : independent.all test = true) {i : Source} {w : Guard.Word} {s : Slice}
    (m : (⟨i,w,s⟩ : Demand) ∈ refs) :
    plainCost (inputs i) w = s.real := by
  have h := List.all_eq_true.mp counts_free.2.2 _ m
  have a := List.all_eq_true.mp q _ (List.contains_iff_mem.mp h)
  exact match_value (entry i w) s a

theorem fill (q : independent.all test = true) : omitted.all test = true := by
  simp only [omitted,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply Reduce.agree_of_price (entry .safe [.L]) ⟨7303479959866859,903293923770000⟩ (by decide)
    change plainCost (inputs .safe) [.L] = _
    rw [safe,
      read q (show (⟨.pool,[.L],⟨39920509186185195653,4940395359538028544⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.low,[.L],⟨167340197404512469,20154213407553624⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.nine,[.L],⟨27344711024879797,3334228224333720⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,Pricing.t,Pricing.v,Pricing.x,Pricing.z]
  · apply Reduce.agree_of_price (entry .safe [.L,.L]) ⟨535454600187379643,37938344798340000⟩ (by decide)
    change plainCost (inputs .safe) [.L,.L] = _
    rw [safe,
      read q (show (⟨.pool,[.L,.L],⟨8775906846721507959637,622489815301791596544⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.low,[.L,.L],⟨9351813221175974183,634857722337939156⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.nine,[.L,.L],⟨1837675331695132151,126033826879814616⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,Pricing.t,Pricing.v,Pricing.x,Pricing.z]
  · apply Reduce.agree_of_price (entry .oriented [.L]) ⟨147185983996958845,20154213407553624⟩ (by decide)
    change plainCost (inputs .oriented) [.L] = _
    rw [orient,
      read q (show (⟨.low,[.L],⟨167340197404512469,20154213407553624⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,debit]
  · apply Reduce.agree_of_price (entry .oriented []) ⟨22817444379067,13329506221927⟩ (by decide)
    change plainCost (inputs .oriented) [] = _
    rw [orient,
      read q (show (⟨.low,[],⟨22817444379067,13329506221927⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,debit]
  · apply Reduce.agree_of_price (entry .oriented [.H]) ⟨159920936947459,15233721396488⟩ (by decide)
    change plainCost (inputs .oriented) [.H] = _
    rw [orient,
      read q (show (⟨.low,[.H],⟨175154658343947,15233721396488⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,debit]
  · apply Reduce.agree_of_price (entry .oriented [.H,.H]) ⟨251323265326387,15233721396488⟩ (by decide)
    change plainCost (inputs .oriented) [.H,.H] = _
    rw [orient,
      read q (show (⟨.low,[.H,.H],⟨266556986722875,15233721396488⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,debit]
  · apply Reduce.agree_of_price (entry .safe [.H]) ⟨54357137033361,4779332930000⟩ (by decide)
    change plainCost (inputs .safe) [.H] = _
    rw [safe,
      read q (show (⟨.pool,[.H],⟨99072545717272337,8713219328991232⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.low,[.H],⟨175154658343947,15233721396488⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.nine,[.H],⟨1818464113604049,158772772587320⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,Pricing.t,Pricing.v,Pricing.x,Pricing.z]
  · apply Reduce.agree_of_price (entry .safe [.H,.H]) ⟨83033659403361,4779332930000⟩ (by decide)
    change plainCost (inputs .safe) [.H,.H] = _
    rw [safe,
      read q (show (⟨.pool,[.H,.H],⟨151352845672469729,8713219328991232⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.low,[.H,.H],⟨266556986722875,15233721396488⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.nine,[.H,.H],⟨2771100749127969,158772772587320⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,Pricing.t,Pricing.v,Pricing.x,Pricing.z]
  · apply Reduce.agree_of_price (entry .safe [.L,.H]) ⟨31207158930004303,1806587847540000⟩ (by decide)
    change plainCost (inputs .safe) [.L,.H] = _
    rw [safe,
      read q (show (⟨.pool,[.L,.H],⟨170540225003555574523,9880790719076057088⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.low,[.L,.H],⟨3663650272863533,205655238852588⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.nine,[.L,.H],⟨35462369396560333,2000536934600232⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,Pricing.t,Pricing.v,Pricing.x,Pricing.z]
  · apply Reduce.agree_of_price (entry .safe [.L,.H,.H]) ⟨42046793072404303,1806587847540000⟩ (by decide)
    change plainCost (inputs .safe) [.L,.H,.H] = _
    rw [safe,
      read q (show (⟨.pool,[.L,.H,.H],⟨20893233774048810641,898253701734187008⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.low,[.L,.H,.H],⟨4897581705979061,205655238852588⟩⟩ : Demand) ∈ refs by decide +kernel),
      read q (show (⟨.nine,[.L,.H,.H],⟨47465591004161725,2000536934600232⟩⟩ : Demand) ∈ refs by decide +kernel)]
    norm_num [Slice.real,Pricing.t,Pricing.v,Pricing.x,Pricing.z]

theorem reduce (q : independent.all test = true) : mergesCheck = true ∧ visitsCheck = true := by
  apply enough
  apply List.all_eq_true.mpr
  intro e he
  cases h : free e
  · apply List.all_eq_true.mp (fill q)
    rw [← counts_free.2.1]
    exact List.mem_filter.mpr ⟨he,by simp [h]⟩
  · exact List.all_eq_true.mp q e (List.mem_filter.mpr ⟨he,h⟩)
end
end HeapBounds.Truncation.Concrete.Count.Unique.Short

#print axioms HeapBounds.Truncation.Concrete.Count.Unique.Short.reduce
