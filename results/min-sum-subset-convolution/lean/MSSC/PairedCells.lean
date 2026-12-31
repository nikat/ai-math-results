import MSSC.CellProduct
import MSSC.SuffixCells

/-! Consecutive prefix/suffix pairs. A cell fixes every prefix letter
and the active positions of each suffix. The width is the product of
the numbers of binary words on these active positions. -/
namespace MSSC.Covering

def pairedCells : Shape → List Shape
  | [] => [[[]]]
  | [p] => prefixCells p
  | p::q::bs => combineCells (prefixCells p) (combineCells (suffixCells q) (pairedCells bs))

def numCells : Shape → Nat
  | [] => 1
  | [p] => classCount p
  | p::q::bs => classCount p * (classCount (supportWord q) * numCells bs)

def numCuts : Shape → Nat
  | [] => 1
  | [_] => 1
  | _::q::bs => classCount (activeWord q) * numCuts bs

theorem pairedCells_mem {B : Shape} {w : List Tint} :
    w ∈ (pairedCells B).flatten ↔ Arranged B w := by
  induction B using pairedCells.induct generalizing w with
  | case1 => simp [pairedCells,Arranged]
  | case2 p => rw [pairedCells,mem_prefixCells]; simp [Arranged]
  | case3 p q bs ih =>
    simp only [pairedCells,mem_combineCells,mem_prefixCells,mem_suffixCells,ih,Arranged]
    constructor
    · rintro ⟨x,hx,v,⟨y,hy,z,hz,rfl⟩,rfl⟩
      exact ⟨_,_,rfl,hx,_,_,rfl,hy,hz⟩
    · rintro ⟨x,v,rfl,hx,y,z,rfl,hy,hz⟩
      exact ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩

theorem pairedCells_length (B : Shape) : (pairedCells B).length = numCells B := by
  induction B using pairedCells.induct with
  | case1 => rfl
  | case2 p => simp [pairedCells,numCells,prefixCells,classCount_eq]
  | case3 p q bs ih =>
    rw [pairedCells,combineCells_length,combineCells_length,suffixCells_length,
      ih,prefixCells,List.length_map,numCells,classCount_eq p]

theorem pairedCells_width (B : Shape) : Width (pairedCells B) (numCuts B) := by
  induction B using pairedCells.induct with
  | case1 => intro c hc; rw [List.mem_singleton.mp hc]; rfl
  | case2 p => exact prefixCells_width p
  | case3 p q bs ih =>
    have h : Width (suffixCells q) (classCount (activeWord q)) := fun _ => suffixCells_width
    simpa only [Nat.one_mul,pairedCells,numCuts] using (prefixCells_width p).combine (h.combine ih)

theorem pairedCells_common (B : Shape) :
    Common (fun i => if i = 2 then (2:Tint) else 0) (pairedCells B) := by
  induction B using pairedCells.induct with
  | case1 =>
    intro c hc x hx y hy
    obtain rfl := List.mem_singleton.mp hc
    rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]
  | case2 p => exact prefixCells_common p _
  | case3 p q bs ih =>
    have h : Common (fun i => if i = 2 then (2:Tint) else 0) (suffixCells q) :=
      fun _ hc _ hx _ hy => suffixCells_support hc hx hy
    exact (prefixCells_common p _).combine (h.combine ih)

theorem paired_factor (B : Shape) : numCells B * numCuts B = partCount B := by
  induction B using pairedCells.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q bs ih =>
    rw [numCells,numCuts,partCount,partCount,←ih,←suffix_factor q]
    ac_rfl

theorem numCuts_pos (B : Shape) : 0 < numCuts B := by
  have pos := partCount_pos B
  rw [←paired_factor] at pos
  exact Nat.pos_of_mul_pos_left pos

theorem numCuts_fine (Z X : List Tint) (b : Nat) :
    numCuts (fine [Z,X] b) = classCount (activeWord X)^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [fine,List.replicate_succ,List.flatten_cons,List.cons_append,List.cons_append,
      List.nil_append,numCuts,←fine,ih,Nat.pow_succ,Nat.mul_comm]

end MSSC.Covering
