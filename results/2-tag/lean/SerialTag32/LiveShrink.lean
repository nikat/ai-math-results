import SerialTag32.LiveRoute

/-! The long bank bounds both bank sizes throughout the unequal
part of a shrink, including all intermediate byte exchanges. -/
namespace SerialTag32.Live
open Source ByteMachine Eco Sorting Shrink Ring
variable {m n C N : Nat}

theorem sweepRoute (p : Program (m+1)) (i : Fin (m+1)) (t k : Bool)
    {u v : Bits} {s} (h : Sweep u v s) (l r : Bits)
    (hu : Size (u ++ l)) (hv : Size (v ++ r))
    (x : (u++l).length ≤ N) (y : (v++r).length ≤ N) :
    ∃ q, Route p N (between i .drain t k (u ++ l) (v ++ r))
      (between i s t q (l ++ v) (r ++ blank v.length)) := by
  induction h generalizing l r k with
  | single la hb =>
    rw [hb.1];obtain ⟨q,s⟩ := drainStep p i t k la hb l r hu hv
    exact ⟨q,.one s ⟨x,y⟩⟩
  | @more a b u v s la hb e _ ih =>
    simp only [List.append_assoc] at hu hv x y ⊢
    obtain ⟨q,step⟩ := drainStep p i t k la hb _ _ hu hv
    rw [e,List.append_assoc,List.append_assoc] at step
    have hx : Size (u ++ (l ++ b)) := by
      unfold Size at hu ⊢;simp only [List.length_append] at hu ⊢
      rwa [show u.length+(l.length+b.length) = a.length+(u.length+l.length) by have := hb.1;omega]
    have hy : Size (v ++ (r ++ blank 8)) := by
      unfold Size at hv ⊢;simp only [List.length_append,blank_length] at hv ⊢
      rwa [show v.length+(r.length+8) = b.length+(v.length+r.length) by have := hb.1;omega]
    obtain ⟨z,f⟩ := ih q _ _ hx hy
      (by have := hb.1;simp at x ⊢;omega) (by have := hb.1;simp at y ⊢;omega)
    rw [List.append_assoc l,List.append_assoc r (blank 8),blank_add] at f
    rw [List.length_append,hb.1]
    exact ⟨z,(Route.one step ⟨x,y⟩).trans f⟩

theorem filterRoute (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    (xs : Rows) (sz : ∃ k : Nat, Eco.short xs = 2^k)
    (h : Wide.Buffer (2*Eco.short xs) (Eco.stop ++ pre xs)) (detect : Sweep (pad xs) (data xs) .last) :
    Route p (2*Eco.short xs) (bank (2*Eco.short xs) t (i,.sf) (Eco.stop ++ pre xs))
      (bank (Eco.short xs) t (i,.align filler) (halfStream xs)) := by
  have big : ∃ j : Nat, Eco.short xs+Eco.short xs = 2^j := by
    obtain ⟨j,e⟩ := sz;exact ⟨j+1,by rw [e,Nat.pow_succ,Nat.mul_two]⟩
  have a : (startA xs).length = Eco.short xs := by simp [startA,Eco.short]
  have b : (mask xs).length = Eco.short xs := by rw [mask,List.length_append,pad,blank_length,stop_ok.1];rfl
  have c : (inv xs).length = Eco.short xs := by rw [inv,List.length_append,data_len];rfl
  have h₁ : Sweep (startA xs) (mask xs) .drain := firstHalf _
  obtain ⟨k,r⟩ := sweepRoute (N:=2*Eco.short xs) p i t true h₁ [] (inv xs)
    (by unfold Size;rw [List.append_nil,a];exact sz)
    (by unfold Size;rw [List.length_append,b,c];exact big)
    (by rw [List.append_nil,a];omega) (by rw [List.length_append,b,c];omega)
  rw [List.append_nil,List.nil_append,b] at r
  obtain ⟨q,s⟩ := sweepRoute (N:=2*Eco.short xs) p i t k detect Eco.stop (raw7 ++ blank (Eco.short xs))
    (by unfold Size;rw [← mask,b];exact sz)
    (by unfold Size;rw [← List.append_assoc,← inv,List.length_append,c,blank_length];exact big)
    (by rw [← mask,b];omega)
    (by rw [← List.append_assoc,← inv,List.length_append,c,blank_length];omega)
  rw [data_len,List.append_assoc (raw7)] at s
  unfold inv at r
  rw [List.append_assoc (data xs)] at r
  exact (((once (firstFilter p i t xs sz h) h).trans r).trans s).trans
    (.one (lastFilter p i t q xs sz) (by
      change (Eco.stop ++ data xs).length ≤ _ ∧ (raw7 ++ (blank (Eco.short xs) ++ pad xs)).length ≤ _
      rw [List.length_append,List.length_append,List.length_append,stop_ok.1,data_len,pad,
        blank_length,blank_length,show raw7.length = 8 by rfl];unfold Eco.short;omega))

theorem prepRoute (p : Program (m+1)) (i : Fin (m+1)) (t : Bool) (vs : Slots)
    (ne : vs ≠ []) (n : Nat) (len : n = 3*(alt false vs).length+2)
    (h : Wide.Buffer (2*Eco.short (alt false vs)) (stream (zeros (n+1) ++ hot vs))) :
    Wide.Buffer (2*Eco.short (alt false vs)) (Eco.stop ++ pre (alt false vs)) ∧
    Route p (2*Eco.short (alt false vs)) (bank (2*Eco.short (alt false vs)) t (i,.si) (stream (zeros (n+1) ++ hot vs)))
      (bank (2*Eco.short (alt false vs)) t (i,.sf) (Eco.stop ++ pre (alt false vs))) := by
  have eq : stream (zeros (n+1) ++ hot vs) = byte filler ++ stream (zeros n ++ hot vs) := by
    rw [show zeros (n+1) = filler::zeros n by simp [zeros,List.replicate_succ]]
    simp [stream]
  rw [eq] at h ⊢
  obtain ⟨a,b⟩ := transfer p (i,.si) _ _ h (byte_ok filler) stop_ok false
    (i,.sj none filler false) rfl t
  have c := passAll (holesTail p i vs ne n none) t a
  have e : pre (alt false vs) = blank (8*n) ++ (Eco.stop ++ data (alt false vs)) := by
    rw [pre,mask,pad,List.append_assoc,← List.append_assoc,blank_add,
      show 2*Eco.short (alt false vs)+8*(alt false vs).length=8*n by unfold Eco.short;omega]
  rw [e]
  exact ⟨c.1,(once b h).trans c.2⟩

theorem alignRoute (p : Program (m+1)) (i : Fin (m+1)) (t : Bool) (xs : Rows)
    (sz : ∃ j : Nat, Eco.short xs = 2^j) :
    Wide.Buffer (Eco.short xs) (stream (aligned xs)) ∧
    Route p (Eco.short xs) (bank (Eco.short xs) t (i,.align filler) (halfStream xs))
      (bank (Eco.short xs) t (i,.sort) (stream (aligned xs))) := by
  obtain ⟨a,r⟩ := passRun (copyAlign p i filler xs) t (blank (Eco.short xs)) (halfBuffer xs sz)
  have e : blank (Eco.short xs) ++ (byte filler ++ data xs) =
      byte filler ++ (blank (Eco.short xs) ++ data xs) := by
    rw [show byte filler = blank 8 by rfl,← List.append_assoc,← List.append_assoc,
      blank_add,blank_add,Nat.add_comm (Eco.short xs)]
  rw [e] at a r
  obtain ⟨b,s⟩ := transfer p (i,.turn) _ _ a (byte_ok filler) stop_ok false (i,.sort) rfl t
  have z : stream (aligned xs) = (blank (Eco.short xs) ++ data xs) ++ Eco.stop := by
    rw [stream,aligned,data_append,zeros_data,show 8*(xs.length+1)=Eco.short xs by unfold Eco.short;omega]
  rw [z]
  exact ⟨b,r.trans (once s a)⟩

theorem shrinkRoute (p : Program (m+1)) (i : Fin (m+1)) (t : Bool)
    {v : Slots} {xs : Rows} (h : Checked C v xs)
    (low : (contents v).length+2 = C/4) (div : ∃ j, C = 8*(j+1))
    (pow : ∃ k : Nat, C = 2^k) :
    ∃ ys, Checked (C/2) v ys ∧ Route p (4*C)
      (bank (4*C) t (i,inspect xs) (Eco.stop ++ data xs))
      (bank (4*(C/2)) t (i,inspect ys) (Eco.stop ++ data ys)) := by
  have l : (live v).length = (contents v).length+1 := by simp [live]
  have form := shape h low div
  obtain ⟨j,eq⟩ := div
  obtain ⟨k,e⟩ := pow
  have a : vacancy xs = true := by
    have n : vacancy xs ≠ false := by rw [ne_eq,(checkSize h).1];omega
    cases hv : vacancy xs
    · exact False.elim (n hv)
    · rfl
  have b := (checkSize h).2.mpr (by omega)
  obtain ⟨buf,step⟩ := transfer p (i,inspect xs) _ _ h.buf stop_ok stop_ok false (i,.si)
    (by simp [Eco.tick,inspect,decideSize,a,b,next]) t
  change Wide.Buffer (4*C) (stream xs) at buf
  change ByteMachine.Edge _ _ _ (bank (4*C) t (i,.si) (stream xs)) at step
  let ys := alt false (live v)
  have ly : ys.length = (live v).length := alt_size _ _
  have small : Eco.short ys = 4*(C/2) := by unfold Eco.short;omega
  have big : 4*C = 2*Eco.short ys := by omega
  have sz : ∃ k : Nat, Eco.short ys = 2^k := ⟨k+1,by rw [Nat.pow_succ,← e];omega⟩
  have ne : live v ≠ [] := by simp [live]
  rw [form,big] at buf
  obtain ⟨u,r⟩ := prepRoute p i t (live v) ne _ (by rw [alt_size]) buf
  have d : Sweep (pad ys) (data ys) .last := detect (contents v) false (by simp;omega)
  have f := filterRoute p i t ys sz u d
  obtain ⟨c,g⟩ := alignRoute p i t ys sz
  obtain ⟨ll,lu,lw⟩ := aligned_effect ys
  obtain ⟨lu',lw'⟩ := alt_effect (live v) false
  have pk : Packed (C/2) v (aligned ys) := by
    refine ⟨by omega,lu.trans lu',?_⟩
    rw [lw,lw'];simp;omega
  rw [small] at c
  obtain ⟨zs,zz,fin⟩ := sortAll p i t pk c
  have merge := (r.trans f).trans (g.widen (show Eco.short ys ≤ 2*Eco.short ys by omega))
  rw [← form] at merge
  have mid : Route p (4*C) (bank (4*C) t (i,.si) (stream xs))
      (bank (4*(C/2)) t (i,.sort) (stream (aligned ys))) := by
    rw [big,← small];exact merge
  exact ⟨zs,zz,((once step h.buf).trans mid).trans (fin.widen (by omega))⟩


end SerialTag32.Live
