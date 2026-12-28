import SerialTag32.Drain

/-! Two filters joined by the drain. These theorems expose the exact inputs
required from the slot controller, including its first and last markers. -/
namespace SerialTag32
namespace Shrink
open Ring Memory Growth Capacity Control

theorem initial_physical (j : Nat) :
    encode (initialA j) = full (j+2) ++ [false] := by
  have hh := toggle_last (full (j+2)) true true
  change toggled true (encode (full (j+2) ++ [true])) = encode (initialA j) at hh
  rw [show full (j+2) ++ [true] = full (j+3) from List.replicate_succ'.symm,
    full_encode (by omega)] at hh
  rw [← hh]
  simp [last, toggled, blank, full]

theorem filter_start (j : Nat) (d : Bits) (c t : Bool) (v : Bits)
    (h : zeros (encode (preMark j ++ endByte d c)) = j+3)
    (hv : Size (controls .filterA t ++ v)) :
    let old := preMark j ++ endByte d c
    play (program masks)
        (pack (mem t false old old) (controls .filterA t ++ v) (registers false)) =
      pack (mem (!t) true (initialA j) (preMark j ++ invertedEnd d c))
        (v ++ List.replicate 16 true) (registers false) := by
  let frontD := preMark j ++ (d ++ [true,c])
  have eq : preMark j ++ endByte d c = frontD ++ [false] := by
    simp [frontD,endByte,List.append_assoc]
  have inv : preMark j ++ invertedEnd d c = frontD ++ [true] := by
    simp [frontD,invertedEnd,List.append_assoc]
  obtain ⟨a,ha,la⟩ := encode_end frontD false
  rw [eq,ha,zeros_append] at h
  have count : zeros (false::a) = j+3 := by simpa [zeros] using h
  have old := mem_end t false false frontD a (frontD ++ [false]) ha la
  have new := mem_end (!t) true false (full (j+2)) (full (j+2))
    (frontD ++ [true]) (initial_physical j) rfl
  dsimp only
  rw [eq,inv,old, initialA,new]
  have step := resize .filterA t (false::a) (encode (frontD ++ [false])) v hv
  have ee : effect .filterA true (false::a) = true :: full (j+2) := by
    simp [effect,count,full,List.replicate_succ]
  have eb : effect .filterA false (encode (frontD ++ [false])) =
      encode (frontD ++ [true]) := toggle_last frontD false true
  rw [ee,eb,show nextT .filterA t = !t by cases t <;> rfl] at step
  exact step

theorem filter_finish (j : Nat) (d : Bits) (c t : Bool) (v : Bits)
    (h : zeros (encode (blank (j+3) ++ lastSend j)) = j+3)
    (hv : Size (controls .filterB t ++ v)) :
    play (program masks)
        (pack (mem t false (retain d c) (blank (j+3) ++ lastSend j))
          (controls .filterB t ++ v) (registers false)) =
      pack (mem t false (retain d c) (blank (j+3)))
        (v ++ List.replicate 16 true) (registers false) := by
  have eq : retain d c = (d ++ [false,c]) ++ [false] := by
    simp [retain,List.append_assoc]
  obtain ⟨a,ha,la⟩ := encode_end (d ++ [false,c]) false
  rw [eq,mem_end _ _ _ _ a _ ha la,mem_end _ _ _ _ a _ ha la,enc_blank]
  have step := resize .filterB t (false::a) (encode (blank (j+3) ++ lastSend j)) v hv
  have ee : effect .filterB false (encode (blank (j+3) ++ lastSend j)) = blank (j+3) := by
    simp [effect,h]; rfl
  rw [ee,show nextT .filterB t = t by cases t <;> rfl] at step
  exact step

/-- Witness the exact contents on entry and exit, plus the two separate
memory calls and the transfers between them. The controller must still
schedule those calls and detect their delimiters. -/
theorem shrink_protocol {n : Nat} (pos : 0 < n) {data : Bits} (len : data.length = 2*n)
    (sz : ∃ k : Nat, 4*n = 2^k) :
    let j := 4*n-3
    let old := prepared n data
    ∃ (d : Bits) (c : Bool), d.length = j ∧ payload n data = endByte d c ∧
    (∀ t v, Size (controls .filterA t ++ v) →
      play (program masks)
          (pack (mem t false old old) (controls .filterA t ++ v) (registers false)) =
        pack (mem (!t) true (initialA j) (preMark j ++ invertedEnd d c))
          (v ++ List.replicate 16 true) (registers false)) ∧
    Calls (initialA j) (preMark j ++ invertedEnd d c)
      (blank (j+3) ++ lastSend j) (firstRead j ++ lastRead d c)
      (retain d c) (blank (j+3) ++ lastSend j) ∧
    (∀ t v, Size (controls .filterB t ++ v) →
      play (program masks)
          (pack (mem t false (retain d c) (blank (j+3) ++ lastSend j))
            (controls .filterB t ++ v) (registers false)) =
        pack (mem t false (retain d c) (blank (j+3)))
          (v ++ List.replicate 16 true) (registers false)) ∧
    stream (retain d c) (blank (j+3)) = retain d c ++ blank (j+3) := by
  let j := 4*n-3
  have m : j+3 = 4*n := by unfold j; omega
  obtain ⟨d,c,hd,hc⟩ := payload_form pos len
  have hm : penult (2*n) = preMark j := by
    rw [penult_form (by omega),show 2*(2*n-1) = j+1 by omega,← blank_add,
      List.append_assoc]
    rfl
  have he : prepared n data = preMark j ++ endByte d c := by rw [prepared,hm,hc]; rfl
  have ha := first_count pos len sz
  rw [he, ← m] at ha
  have hb := second_count pos sz
  rw [drained,tail_form pos] at hb
  have hb' : zeros (encode (blank (j+3) ++ lastSend j)) = j+3 := by rw [m]; exact hb
  refine ⟨d,c,hd,hc,?_,twice j d c hd (by rw [m];exact sz),?_,?_⟩
  · intro t v hv
    rw [he]
    exact filter_start j d c t v ha hv
  · intro t v hv
    exact filter_finish j d c t v hb' hv
  · have l : (retain d c).length = j+3 := by simp [retain,hd,j]
    exact congrArg (· ++ blank (j+3)) (xor_zero _ _ l).1

end Shrink
end SerialTag32
