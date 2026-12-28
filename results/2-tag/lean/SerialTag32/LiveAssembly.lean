import SerialTag32.LiveSynthesis

/-! Short device calls may resize a bank. Each period contains just
two such calls. Charge an absolute factor per call, independently of
the number of Boolean selections. -/
namespace SerialTag32.Live
open Control Space Device Assembly Ring FiniteControl
open Raw (put padded)
open Paired (blanks blank_length Codeword)
variable {B : Nat}

def widen (B : Nat) := 2^129*B
def peak (B : Nat) := 2^128*widen (widen B)

theorem port {n w : Nat} {p : Codeword} {fr fr' : Banks} {x y : Bits}
    (hw : Width n) (h : Port p w fr x fr' y) (zs : Bits)
    (len : (x ++ zs).length = n) (sz : p.length ≤ 128)
    (cap : dataSize fr+4*n+5 ≤ B) :
    Peak (2^128*widen B) (invoke n w p) (put fr (padded (x++zs)) false) ∧
    dataSize fr'+4*n+5 ≤ widen B := by
  let v := zs ++ blanks (3*n)
  have l : v.length+w=4*n := by
    simp only [v,List.length_append,blank_length]
    rw [List.length_append,h.input] at len;omega
  have a := h.action v (capacity n hw _ (by rw [List.length_append,h.input];omega))
  have b := unit (fr:=fr) (x:=x++v) (a:=false) (B:=B) sz
    (by rw [List.length_append,h.input];omega)
  have f := b.back
  rw [a,Raw.put,pack,plus] at f
  have g : dataSize fr'+4*n+5 ≤ widen B := by unfold widen;omega
  refine ⟨?_,g⟩
  rw [invoke,padded,len,List.append_assoc]
  apply Peak.append (b.mono (by unfold widen;omega))
  change Peak _ _ (play p (put fr (x++v) false))
  rw [a,show 4*n-w=v.length by omega]
  exact skip v y false h.finish (capacity n hw _ (by rw [List.length_append,h.output,l]))
    (by rw [List.length_append,h.output,l];exact g)

theorem request {n d w : Nat} {p : Codeword} {fr fr' : Banks} {x y : Bits}
    (hw : Width n) (lo : 1<n) (h : Port p w fr x fr' y) (F : Bits → Bits)
    (xs zs : Bits) (ok : MapOK n F xs (x++zs)) (hd : d≤n) (sh : Burst.Short d xs)
    (sz : p.length ≤ 128) (cap : dataSize fr+4*n+5 ≤ B) :
    Peak (2^128*widen B) (Burst.preload n d w F p) (put fr (padded xs) false) ∧
    dataSize fr'+4*n+5 ≤ widen B := by
  obtain ⟨l,r,e,b⟩ := ok
  obtain ⟨a,c⟩ := port hw h zs r sz cap
  refine ⟨?_,c⟩
  rw [Burst.preload]
  apply Peak.append ((map h.start n d hw lo F xs l (by rw [e,r]) hd sh cap).mono
    (by unfold widen;omega))
  rw [Burst.balanced h.start n d hw lo F xs l (by rw [e,r]) hd sh (by rw [e,b]),e]
  exact a

theorem setup {fr : Banks} (hf : high fr) {n : Nat} (hw : Width n) (xs : Bits)
    (hx : xs.length+1=n) (cap : dataSize fr+4*n+5 ≤ B) :
    Peak (2^128*B) (Raw.skip (4*n-1)) (closed fr xs) := by
  let v := (padded (false::xs)).tail
  have l : v.length+1 = 4*n := by simp [v,padded];omega
  rw [show 4*n-1=v.length by omega]
  exact skip v [false] false (high_flip hf true) (capacity n hw _ (by simp [l]))
    (by simp;omega)

theorem assemble {n d : Nat} (hd : d≤n) (hw : Width n) (lo : 1<n)
    {L : Logic} {fr fr' : Banks} {xs ys : Bits} {a : Bool}
    (h : Burst.Transaction n d L fr xs fr' a ys) (cap : dataSize fr+4*n+5 ≤ B) :
    Peak (peak B) (Burst.compile n d L).body (closed fr xs) := by
  obtain ⟨f,x,y,z,p,q,r,first,second,h₁,h₂,h₃,m₁,m₂,m₃⟩ := h
  obtain ⟨s,t⟩ := request hw lo first _ _ _ m₁ hd h₁ (by decide) cap
  obtain ⟨u,v⟩ := request hw lo second _ _ _ m₂ hd h₂ (by decide) t
  have last : ys.length+1=n := m₃.2.1
  change Peak _ (Burst.core n d L ++ (keep 10).masks) _
  apply Peak.append
  · rw [Burst.core]
    apply Peak.append ((setup first.start hw xs m₁.1 cap).mono (by unfold peak widen;omega))
    rw [Assembly.enter first.start hw xs m₁.1]
    apply Peak.append (s.mono (by unfold peak widen;omega))
    rw [Burst.preload_spec hw lo first L.before _ _ m₁.1 m₁.2.2.1 m₁.2.1 hd h₁ m₁.2.2.2]
    apply Peak.append u
    rw [Burst.preload_spec hw lo second L.between _ _ m₂.1 m₂.2.2.1 m₂.2.1 hd h₂ m₂.2.2.2]
    exact map second.finish _ _ hw lo _ _ m₃.1 (by rw [m₃.2.2.1,m₃.2.1]) hd h₃ v
  · have combined : Burst.Transaction n d L fr xs fr' a ys :=
      ⟨f,x,y,z,p,q,r,first,second,h₁,h₂,h₃,m₁,m₂,m₃⟩
    rw [(Burst.run hd hw lo combined).1]
    exact unit (by decide) (by simp [padded];omega)

end SerialTag32.Live
