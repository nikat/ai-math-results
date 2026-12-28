import SerialTag32.EcoCheck

/-! Recovery of the four significant bits from two enlarged bytes.
No hypothesis on the even positions of the enlarged stream. -/
namespace SerialTag32.Eco
open Growth Source

def double : Rows → Rows
  | [] => []
  | x::xs => x :: hole x.2 :: double xs

def grown (xs : Rows) := double xs ++ [hole true]

def joinG (d e : Bits) :=
  make (unpackG d).1 (unpackG d).2 (unpackG e).1 (unpackG e).2

inductive Paired : Bits → Rows → Prop where
  | last {d e} (a : Wide.Byte d) (b : Wide.Byte e) (c : joinG d e = none) : Paired (d++e) []
  | row {d e v x xs} (a : Wide.Byte d) (b : Wide.Byte e) (c : joinG d e = some x)
      (f : (unpackG d).1 = x.2) (r : Paired v xs) : Paired (d++(e++v)) (x::xs)

theorem half {v : Bits} {x y : Bool} {rest : Bits}
    (h : odds v = x::false::y::false::rest) :
    ∃ d w, v = d ++ w ∧ Wide.Byte d ∧ unpackG d = (x,y) ∧ odds w = rest := by
  match v with
  | a::b::c::f::g::i::j::l::w =>
    simp only [odds,List.cons.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,q⟩ := h
    exact ⟨[a,b,c,false,g,i,j,false],w,rfl,⟨rfl,rfl⟩,rfl,q⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] |
    [_,_,_,_,_,_] | [_,_,_,_,_,_,_] => simp [odds] at h

theorem both {v : Bits} {m x y z : Bool} {rest : Bits}
    (h : odds v = Codec.byte m x y z ++ rest) :
    ∃ d e w, v = d ++ (e ++ w) ∧ Wide.Byte d ∧ Wide.Byte e ∧
      joinG d e = make m x y z ∧ (unpackG d).1 = m ∧ odds w = rest := by
  have a : odds v = m::false::x::false::y::false::z::false::rest := h
  obtain ⟨d,r,rfl,hd,u,b⟩ := half a
  obtain ⟨e,w,rfl,he,t,c⟩ := half b
  exact ⟨d,e,w,rfl,hd,he,by rw [joinG,u,t],by rw [u],c⟩

theorem recovered {xs : Rows} {v : Bits} (h : odds v = stream xs)
    (l : v.length = 2*(stream xs).length) : Paired v xs := by
  induction xs generalizing v with
  | nil =>
    have a : odds v = Codec.byte false false false true ++ [] := h
    obtain ⟨d,e,w,rfl,hd,he,c,_,_⟩ := both a
    rw [List.length_append,List.length_append,hd.1,he.1,stream_len,List.length_nil] at l
    rw [List.eq_nil_of_length_eq_zero (show w.length=0 by omega),List.append_nil]
    exact .last hd he c
  | cons x xs ih =>
    rw [stream,data_cons,List.append_assoc] at h l
    have aux : ∃ d e w, v = d ++ (e ++ w) ∧ Wide.Byte d ∧ Wide.Byte e ∧
        joinG d e = some x ∧ (unpackG d).1 = x.2 ∧ odds w = stream xs := by
      rw [← unpack_byte x]
      rcases x with ⟨_ | (_ | ⟨s,b⟩),m⟩
      · exact both (m:=m) (x:=false) (y:=false) (z:=false) h
      · exact both (m:=m) (x:=true) (y:=true) (z:=false) h
      · exact both (m:=m) (x:=s) (y:=!s) (z:=b) h
    obtain ⟨d,e,w,rfl,hd,he,c,f,a⟩ := aux
    rw [List.length_append,List.length_append,hd.1,he.1,List.length_append,(byte_ok x).1] at l
    exact .row hd he c f (ih a (by unfold stream;omega))

theorem Paired.safe {v : Bits} {xs : Rows} (h : Paired v xs) : Wide.Safe v := by
  induction h with
  | last hd he _ =>
    apply Wide.safe_cons hd
    intro j hj
    have := he.1
    rw [show 8*j+7=7 by omega];exact he.2
  | row a b _ _ _ ih => exact Wide.safe_cons a (Wide.safe_cons b ih)

theorem Paired.read {m : Nat} {v : Bits} {xs : Rows} (h : Paired v xs)
    (p : Program (m+1)) (i : Fin (m+1)) (q : Sym) (f : Bool) :
    Pass p (i,.gi q f) v (send q ++ (byte (hole f) ++ data (double xs))) (i,.gt) := by
  induction h generalizing q f with
  | @last d e a b c =>
    rw [double,data_nil,List.append_nil]
    apply Pass.cons a (send_ok _) rfl (q:=(i,.gj (unpackG d).1 (unpackG d).2 f)) rfl
    exact single b (byte_ok _) rfl (by unfold joinG at c;simp [tick,c,next])
  | @row d e v x xs a b c k _ ih =>
    rw [double,data_cons,data_cons]
    apply Pass.cons a (send_ok _) rfl (q:=(i,.gj (unpackG d).1 (unpackG d).2 f)) rfl
    apply Pass.cons b (byte_ok _) rfl (q:=(i,.gi (some x) x.2))
    · unfold joinG at c;simp only [tick,c,next];rw [k]
    · exact ih _ _

end SerialTag32.Eco
