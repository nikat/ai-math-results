import ClockSpectra.TraceShort
import ClockSpectra.OddGeneralApprox

/-!
# Four flips from an adjacent pair

A pair with one site at each parity on a circle of four sites is adjacent.
Its rotations generate every even row. We use this on two bits and on the
last two of three bits with the first bit prescribed.
-/
namespace ClockSpectra.Trace
open OddGeneral

variable {P : Rules} {d : Nat} {w u v : Word}

def Idle (P : Rules) (d : Nat) (w : Word) :=
  ∀ p : Bits, p.length < d → bit P w p = false

theorem Idle.out (h : Idle P d w) (p : Bits) (hp : p.length ≤ d) :
    feed P (w.flatMap P) p = p := by
  have ha : Agree P d w [] := fun q hq => by simpa [bit,flipAt] using h q hq
  rw [ha.feed_eq p hp,List.flatMap_nil,feed_empty]

theorem Idle.join (h : Idle P d u) (v : Word) (p : Bits) (hp : p.length ≤ d) :
    bit P (u++v) p = (bit P u p ^^ bit P v p) := by rw [bit_join,h.out p hp]

theorem Idle.mul (h : Idle P d u) (g : Idle P d v) : Idle P d (u++v) := by
  intro p hp
  rw [h.join v p (Nat.le_of_lt hp),h p hp,g p hp]; rfl

theorem idle2 (hr : bit P w [] = false) (hc : ∀ x, bit P w [x] = false) :
    Idle P 2 w := by
  rintro (_|⟨x,_|⟨y,p⟩⟩) hp
  · exact hr
  · exact hc x
  · simp at hp; omega

theorem idle3 (h : Idle P 2 w) (hc : ∀ x y, bit P w [x,y] = false) :
    Idle P 3 w := by
  rintro (_|⟨x,_|⟨y,_|⟨z,p⟩⟩⟩) hp
  · exact h [] (by decide)
  · exact h [x] (by simp)
  · exact hc x y
  · simp at hp; omega

theorem idle4 (h : Idle P 3 w) (hc : ∀ x y z, bit P w [x,y,z] = false) :
    Idle P 4 w := by
  rintro (_|⟨x,_|⟨y,_|⟨z,_|⟨t,p⟩⟩⟩⟩) hp
  · exact h [] (by decide)
  · exact h [x] (by simp)
  · exact h [x,y] (by simp)
  · exact hc x y z
  · simp at hp; omega

private theorem copied (hc : P 2 = [2]) : Idle P 4 ([2] ++ copies 15) := by
  have inc {n} (j : Nat) (h : fixes P n (copies j) = true) :
      fixes P (n+1) (copies (2*j)) = true := by
    have he : copies (2*j) = double (copies j) := by
      clear h
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Nat.mul_succ]
        change 2 :: 2 :: copies (2*j) = 2 :: 2 :: double (copies j)
        rw [ih]
    apply fixed_succ.mpr
    rw [he]
    refine ⟨by simp [parity,double_length],?_⟩
    intro x
    rw [sweep_double,copy_block hc]
    exact h
  have h : fixes P 4 (([2] ++ copies 15).flatMap P) = true := by
    change fixes P 4 ((copies 16).flatMap P) = true
    rw [copy_block hc]
    exact inc 8 (inc 4 (inc 2 (inc 1 rfl)))
  intro p hp
  have hf := (fixes_iff ..).mp h
  have hv := hf (p ++ [false]) (by simp; omega)
  rw [feed_last,hf p (Nat.le_of_lt hp)] at hv
  simpa [bit] using hv

private def turn (w : Word) : Word := [2] ++ (w ++ copies 15)

private theorem turn_parity (h : parity w = false) : parity (turn w) = false := by
  rw [turn,parity_append,parity_append,h]; rfl

private theorem turn_bit (hc : P 2 = [2]) (h : Idle P d w) (hd : d ≤ 3)
    (p : Bits) (hp : p.length ≤ d) :
    bit P (turn w) p = bit P w (feed P [2] p) := by
  have ht := copied hc p (by omega)
  rw [bit_join,List.flatMap_cons,List.flatMap_nil,List.append_nil,hc] at ht
  rw [turn,bit_join,List.flatMap_cons,List.flatMap_nil,List.append_nil,hc,
    h.join _ _ (by simpa using hp)]
  exact (by decide : ∀ a b c : Bool, (a ^^ c) = false → (a ^^ (b ^^ c)) = b) _ _ _ ht

private theorem turned (hc : P 2 = [2]) (h : Idle P d w) (hd : d ≤ 3) :
    Idle P d (turn w) := by
  intro p hp
  rw [turn_bit hc h hd p (Nat.le_of_lt hp)]
  exact h _ (by simpa using hp)

abbrev Row := Bool → Bool → Bool
def mass (f : Row) := (f false false ^^ f false true) ^^ (f true false ^^ f true true)
def edge (f : Row) := ∀ x, (f x false ^^ f x true) = true
private def rot (f : Row) : Row := fun x y => f (!x) (y ^^ !x)
private def pair (i j : Bool) : Row := fun x y => y == (if x then j else i)

private theorem rotate_pair (i j : Bool) : rot (pair i j) = pair (!j) i := by
  funext x y
  cases i <;> cases j <;> cases x <;> cases y <;> rfl

private theorem is_pair {f : Row} (he : edge f) :
    f = pair (f false true) (f true true) := by
  funext x y
  have heq := (by decide : ∀ a b c : Bool, (a ^^ b) = true →
    (if c then b else a) = (c == b)) (f x false) (f x true) y (he x)
  cases x <;> cases y <;> exact heq

private theorem span (W : Row → Prop)
    (add : ∀ f g, W f → W g → W (fun x y => f x y ^^ g x y))
    (cycle : ∀ f, W f → W (rot f)) {e : Row} (h : W e) (he : edge e)
    (f : Row) (hf : mass f = false) : W f := by
  rw [is_pair he] at h
  have all : ∀ i j, W (pair i j) := by
    generalize e false true = a, e true true = b at h
    have h1 := cycle _ h
    rw [rotate_pair] at h1
    have h2 := cycle _ h1
    rw [rotate_pair] at h2
    have h3 := cycle _ h2
    rw [rotate_pair] at h3
    intro i j
    cases a <;> cases b <;> cases i <;> cases j <;> assumption
  by_cases hg : edge f
  · rw [is_pair hg]; exact all _ _
  have hs : ∀ x, f x false = f x true := by
    have he' : ¬ ((f false false ^^ f false true) = true ∧
        (f true false ^^ f true true) = true) := fun h => hg (by
          intro x; cases x; exact h.1; exact h.2)
    have h0 := (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = false →
      ¬ ((a ^^ b) = true ∧ (c ^^ d) = true) → a=b ∧ c=d) _ _ _ _ hf he'
    intro x; cases x; exact h0.1; exact h0.2
  have heq : f = fun x y => pair false false x y ^^ pair (f false false) (f true false) x y := by
    funext x y
    cases x <;> cases y <;> simp [pair,hs]
  rw [heq]
  exact add _ _ (all _ _) (all _ _)

def Attain2 (P : Rules) (f : Row) := ∃ w : Word,
  parity w = false ∧ Idle P 2 w ∧ ∀ x y, bit P w [x,y] = f x y

def Attain3 (P : Rules) (a : Bool) (f : Row) := ∃ w : Word,
  parity w = false ∧ Idle P 3 w ∧
    ∀ x y z, bit P w [x,y,z] = if x = a then f y z else false

theorem span2 (hc : P 2 = [2]) {e : Row} (h : Attain2 P e) (he : edge e)
    (f : Row) (hf : mass f = false) : Attain2 P f := by
  refine span (Attain2 P) ?_ ?_ h he f hf
  · rintro a b ⟨u,hu,gu,fu⟩ ⟨v,hv,gv,fv⟩
    refine ⟨u++v,by rw [parity_append,hu,hv]; rfl,gu.mul gv,?_⟩
    intro x y
    rw [gu.join v _ (by simp),fu,fv]
  · rintro a ⟨u,hu,gu,fu⟩
    refine ⟨turn u,turn_parity hu,turned hc gu (by decide),?_⟩
    intro x y
    rw [turn_bit hc gu (by decide) _ (by simp)]
    have hs : feed P [2] [x,y] = [!x,y ^^ !x] := by cases x <;> simp [feed,sweep,hc]
    rw [hs,fu]; rfl

private theorem shifted (hc : P 2 = [2]) {a : Bool} {f : Row} (h : Attain3 P a f) :
    Attain3 P (!a) (if a then rot f else f) := by
  obtain ⟨u,hu,gu,fu⟩ := h
  refine ⟨turn u,turn_parity hu,turned hc gu (by decide),?_⟩
  intro x y z
  rw [turn_bit hc gu (by decide) _ (by simp)]
  have hs : feed P [2] [x,y,z] = [!x,y ^^ !x,z ^^ (!x && !y)] := by
    cases x <;> cases y <;> simp [feed,sweep,hc]
  rw [hs,fu]
  cases a <;> cases x <;> simp [rot]

theorem span3 (hc : P 2 = [2]) {a : Bool} {e : Row} (h : Attain3 P a e) (he : edge e)
    (i : Bool) (f : Row) (hf : mass f = false) : Attain3 P i f := by
  have ha : ∃ g, Attain3 P i g ∧ edge g := by
    by_cases hi : i = a
    · exact ⟨e,hi.symm ▸ h,he⟩
    rw [show i = !a by cases i <;> cases a <;> simp_all]
    refine ⟨_,shifted hc h,?_⟩
    intro x
    have he' (b) : e b false ≠ e b true := by simpa using he b
    cases a <;> cases x <;> simp [rot,Bool.xor_comm,he']
  obtain ⟨g,hg,eg⟩ := ha
  refine span (Attain3 P i) ?_ ?_ hg eg f hf
  · rintro r s ⟨u,hu,gu,fu⟩ ⟨v,hv,gv,fv⟩
    refine ⟨u++v,by rw [parity_append,hu,hv]; rfl,gu.mul gv,?_⟩
    intro x y z
    rw [gu.join v _ (by simp),fu,fv]
    split <;> rfl
  · intro r hr
    have h2 := shifted hc (shifted hc hr)
    cases i <;> exact h2

end ClockSpectra.Trace
