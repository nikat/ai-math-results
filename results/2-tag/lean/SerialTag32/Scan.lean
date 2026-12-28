import SerialTag32.Fifo

/-! One streaming map with a one-byte delay. A temporary code outside
the slot alphabet terminates the sweep. The controller emits the last
pending byte while consuming this temporary code. -/
namespace SerialTag32
namespace Scan
open ByteMachine Fifo
open Stacks

def sentinel := Codec.byte true true true true

def Byte (xs : Bits) := xs.length = 8 ∧ Clear xs
theorem temp : Byte sentinel := ⟨rfl,byte _ _ _ _⟩

def Good (F : Bits → Bits) (d : Bits) :=
  Byte d ∧ d ≠ sentinel ∧ Byte (F d)

def machine (F : Bits → Bits) : Machine :=
  ⟨8,id,fun _ d => ⟨.idle,decide (d = sentinel),if d = sentinel then sentinel else F d⟩⟩

/-- One or more byte steps, with a report at the very last step. -/
def Emits (M : Machine) (b d : Config) :=
  ∃ i c, Trace M i b c ∧ Edge M c true d

theorem before {M : Machine} {b c d : Config} (h : Edge M b false c) (g : Emits M c d) :
    Emits M b d := by
  obtain ⟨i,e,tr,last⟩ := g
  exact ⟨i+1,e,.more h tr,last⟩

theorem shift {n : Nat} {F : Bits → Bits} {q d tail : Bits} (t k : Bool)
    (h : Buffer n (d ++ tail)) (a : Byte q) (g : Good F d) :
    Buffer n (tail ++ q) ∧ ∃ t' k',
      Edge (machine F) (config n q (d ++ tail) t k) false
        (config n (F d) (tail ++ q) t' k') := by
  have e := Fifo.step (machine F) q d tail h g.1.1 a.1 a.2 rfl (by simp [machine,g.2.1,g.2.2.1]) t k
  simpa only [machine,id_eq,g.2.1,decide_false,↓reduceIte] using e

theorem sweep {n : Nat} {F : Bits → Bits} (xs : List Bits)
    (g : ∀ x ∈ xs, Good F x) (us q : Bits) (a : Byte q) (t k : Bool)
    (h : Buffer n (xs.flatten ++ (sentinel ++ us))) :
    ∃ t' k', Emits (machine F) (config n q (xs.flatten ++ (sentinel ++ us)) t k)
      (config n sentinel (us ++ (q ++ (xs.map F).flatten)) t' k') := by
  induction xs generalizing us q t k with
  | nil =>
    have z := Fifo.step (machine F) q sentinel us h temp.1 a.1 a.2 rfl
    have len : sentinel.length = 8 := rfl
    obtain ⟨_,u,v,w⟩ := z (by simp [machine,len]) t k
    simp only [machine,decide_true,id_eq,↓reduceIte] at w
    rw [List.map_nil,List.flatten_nil,List.append_nil]
    exact ⟨u,v,0,_,.here _,w⟩
  | cons x xs ih =>
    have gx := g x (by simp)
    rw [List.flatten_cons,List.append_assoc] at h ⊢
    obtain ⟨ht,u,v,e⟩ := shift t k h a gx
    rw [List.append_assoc,List.append_assoc] at ht e
    obtain ⟨i,j,done⟩ := ih (fun y hy => g y (by simp [hy])) (us ++ q) (F x) gx.2.2 u v ht
    rw [List.map_cons,List.flatten_cons]
    rw [List.append_assoc us] at done
    exact ⟨i,j,before e done⟩

theorem all {n : Nat} {F : Bits → Bits} (xs : List Bits)
    (g : ∀ x ∈ xs, Good F x) (h : Buffer n xs.flatten) :
    ∃ t k, Emits (machine F) (config n sentinel xs.flatten false false)
      (config n sentinel (xs.map F).flatten t k) := by
  cases xs with
  | nil => obtain ⟨i,l⟩ := h.even;have := h.len;simp at this;omega
  | cons x xs =>
    have gx := g x (by simp)
    rw [List.flatten_cons] at h ⊢
    obtain ⟨ht,u,v,e⟩ := shift false false h temp gx
    rw [← List.append_nil sentinel] at ht
    obtain ⟨i,j,done⟩ := sweep xs (fun y hy => g y (by simp [hy])) [] (F x) gx.2.2 u v ht
    simp only [List.append_nil,List.nil_append] at done
    exact ⟨i,j,before e done⟩

theorem report {ι : Type} {M : Machine} {b d : Config} (l : b.state.length = M.width)
    (f : Frame ι) (wf : well f) (h : Emits M b d) (out : frontOf d = Codec.banks d.t d.k f) :
    Codec.Exact (ByteMachine.encode M b) (read f).left (read f).right := by
  obtain ⟨i,c,tr,last⟩ := h
  obtain ⟨q,z⟩ := trace tr (represents M b l)
  obtain ⟨yes,ans,_⟩ := cycle z last
  obtain ⟨tail,eq⟩ := ans rfl
  rw [out] at eq
  obtain ⟨data,t,stop,finish,access⟩ := Loop.halt _ (exponent M)
    (Nat.le_of_lt Nat.lt_log2_self) (valid M b) i q yes
  rw [eq] at access
  exact Codec.correct finish d.t d.k f wf tail access

end Scan
end SerialTag32
