import Std

/-!
# Compiling banks of scalar functions to an arithmetic RAM

An instruction reads two arbitrary registers or literals, performs one
field addition or multiplication and pushes its result into a fresh cell.
Banks are described extensionally. The same instructions are required to
work for every input w. Intermediate cells are retained.
-/
namespace DualColoring.RAM
open Lean.Grind

structure Mem (Ω F : Type) where
  bank : List (Ω → F)

variable {Ω F : Type} {A B C : Mem Ω F} {x y : Ω → F}

def Mem.Has (A : Mem Ω F) (x : Ω → F) : Prop :=
  x ∈ A.bank ∨ ∃ a, x = fun _ => a

instance : LE (Mem Ω F) := ⟨fun U V => ∀ z, U.Has z → V.Has z⟩

theorem Mem.refl (A : Mem Ω F) : A ≤ A := fun _ h => h
theorem Mem.trans (h : A ≤ B) (g : B ≤ C) : A ≤ C := fun _ e => g _ (h _ e)
theorem Has.lit (A : Mem Ω F) (a : F) : A.Has (fun _ => a) := .inr ⟨a,rfl⟩
theorem Has.mono (h : A.Has x) (e : A ≤ B) : B.Has x := e _ h
theorem Mem.Has.mono (h : A.Has x) (e : A ≤ B) : B.Has x := e _ h

def Mem.push (A : Mem Ω F) (x : Ω → F) : Mem Ω F := ⟨x :: A.bank⟩

theorem Mem.keep (A : Mem Ω F) (x : Ω → F) : A ≤ A.push x :=
  fun _ h => h.imp_left (List.mem_cons_of_mem _)

variable [CommSemiring F]

inductive Steps : Mem Ω F → Nat → Mem Ω F → Prop
  | nil (A : Mem Ω F) : Steps A 0 A
  | op {A : Mem Ω F} {x y : Ω → F} (hx : A.Has x) (hy : A.Has y) (b : Bool) :
      Steps A 1 (A.push (fun w => if b then x w * y w else x w + y w))
  | cat {A B C : Mem Ω F} {c d : Nat} : Steps A c B → Steps B d C → Steps A (c+d) C

variable {c d : Nat}

theorem Steps.ext (h : Steps A c B) : A ≤ B := by
  induction h with
  | nil => exact Mem.refl _
  | op => exact Mem.keep _ _
  | cat _ _ ih ik => exact Mem.trans ih ik

theorem Steps.lift (h : Steps A c B) (e : A ≤ C) : ∃ D, Steps C c D ∧ B ≤ D := by
  induction h generalizing C with
  | nil => exact ⟨C,.nil _,e⟩
  | op hx hy b =>
    refine ⟨_,.op (e _ hx) (e _ hy) b,?_⟩
    intro z hz
    rcases hz with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl List.mem_cons_self
      · exact Mem.keep _ _ _ (e _ (.inl h))
    · exact .inr h
  | cat _ _ ih ik =>
    obtain ⟨U,hu,lu⟩ := ih e
    obtain ⟨V,hv,lv⟩ := ik lu
    exact ⟨V,.cat hu hv,lv⟩

def Build (A : Mem Ω F) (c : Nat) (P : Mem Ω F → Prop) : Prop :=
  ∃ B d, d ≤ c ∧ Steps A d B ∧ P B

namespace Build
variable {P Q : Mem Ω F → Prop}

theorem pure (h : P A) : Build A 0 P := ⟨A,0,Nat.le_refl _,.nil _,h⟩

theorem add (hx : A.Has x) (hy : A.Has y) :
    Build A 1 (fun B => B.Has (fun w => x w + y w)) :=
  ⟨_,1,Nat.le_refl _,.op hx hy false,.inl List.mem_cons_self⟩

theorem mul (hx : A.Has x) (hy : A.Has y) :
    Build A 1 (fun B => B.Has (fun w => x w * y w)) :=
  ⟨_,1,Nat.le_refl _,.op hx hy true,.inl List.mem_cons_self⟩

theorem bind (h : Build A c P) (k : ∀ B, A ≤ B → P B → Build B d Q) :
    Build A (c+d) Q := by
  obtain ⟨B,i,hi,p,r⟩ := h
  obtain ⟨C,j,hj,q,s⟩ := k _ p.ext r
  exact ⟨C,i+j,Nat.add_le_add hi hj,.cat p q,s⟩

theorem weaken (h : Build A c P) (le : c ≤ d) : Build A d P := by
  obtain ⟨B,i,hi,p,r⟩ := h
  exact ⟨B,i,Nat.le_trans hi le,p,r⟩

theorem map (h : Build A c P) (f : ∀ B, A ≤ B → P B → Q B) : Build A c Q := by
  obtain ⟨B,i,hi,p,r⟩ := h
  exact ⟨B,i,hi,p,f _ p.ext r⟩

theorem lift (h : Build A c P) (e : A ≤ B) (mono : ∀ {U V}, U ≤ V → P U → P V) :
    Build B c P := by
  obtain ⟨C,i,hi,p,r⟩ := h
  obtain ⟨D,q,l⟩ := p.lift e
  exact ⟨D,i,hi,q,mono l r⟩

theorem batch {ι : Type} (l : List ι) (c : Nat) (P : ι → Mem Ω F → Prop)
    (mono : ∀ i {B C}, B ≤ C → P i B → P i C) (each : ∀ i ∈ l, Build A c (P i)) :
    Build A (l.length*c) (fun B => ∀ i ∈ l, P i B) := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact pure (by simp)
  | cons i l ih =>
    rw [List.length_cons,Nat.succ_mul]
    apply (ih (fun j hj => each j (List.mem_cons_of_mem _ hj))).bind
    intro B e hb
    apply ((each i List.mem_cons_self).lift e (fun h => mono i h)).map
    intro C g hc j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hc
    · exact mono _ g (hb _ hj)

end Build
end DualColoring.RAM
