import MSSC.MomentRead

/-! Each moving record now has a sparse integer cell key and a signed
payload. Only the three prepared axis arrays and the current translated
mask are accessed. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join CellSumK

variable {n H W a x i j r b β k q : Nat} {m : Mem} {v : Int}
  {T J E : Index n} {D : MapSpec n} {u : Mask.Addr D.bits} {ρ : Roles}
  {F : Fin n → Bool} {f g h : Table n} {e : OrderK.Report}

private def fetch (j b i : Nat) : Cmd :=
  .seq (.op (.add j b i)) (.op (.load j j))

private theorem fetch_eval (ptr : m b = x) (idx : m i = r) (data : m (x+r) = v)
    (dj : j ≤ 79) (db : b ≤ 79) (di : i ≤ 79) (lo : 80 ≤ x)
    (last : Addr H W (x+r)) (fit : Data W v) :
    ∃ t, Eval H W (fetch j b i) m t 2 ∧ t j = v ∧ (∀ l, l ≠ j → t l = m l) := by
  have reg := last.down (j:=j) (by omega)
  have e₁ := Eval.binary .add (m:=m) reg (last.down (j:=b) (by omega))
    (last.down (j:=i) (by omega)) last.data (by simp [Bin.apply,ptr,idx])
  have e₂ := Eval.load (m:=write m j (x+r : Nat)) reg reg last fit (write_same ..)
    ((write_other (by omega) _ _).trans data)
  exact ⟨_,e₁.seq e₂,write_same ..,fun _ ne => by simp [write,ne]⟩

def payload : Cmd :=
  .seq (fetch 11 40 6) (.seq (fetch 12 41 7) (.seq (fetch 13 42 22)
    (.seq (.op (.add 11 11 12)) (.op (.sub 11 11 13)))))

local notation "X₀" => AxisK.X β k f g h ρ
local notation "Y₀" => AxisK.Y β k f g h ρ
local notation "Z₀" => AxisK.Z β k f g h ρ
local notation "P₀" => residualPayload X₀ Y₀ Z₀

theorem payload_eval (rd : AxisK.Prepared β k q f g h ρ m) (hk : k ≤ β)
    (left : m 6 = E.val) (right : m 7 = J.val) (target : m 22 = T.val)
    (last : Addr H W (135*2^n)) (bits : n+β+10 ≤ W) :
    ∃ t, Eval H W payload m t 8 ∧ t 11 = P₀ E J T ∧
      Data W (P₀ E J T) ∧ (∀ j, j < 11 ∨ 13 < j → t j = m j) := by
  have hh := AxisK.minima_bound rd.scaled hk
  rw [rd.height] at hh
  have pos := Nat.two_pow_pos n
  have lo := AxisK.shiftedX_bound f g hk hh ρ E
  have hi := AxisK.shiftedY_bound f g hk hh ρ J
  have endAt := AxisK.shiftedZ_bound f g hk hh ρ T
  have bound : (X₀ E+Y₀ J).natAbs ≤ 2^(n+β+7) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add lo hi)
  have le : (P₀ E J T).natAbs ≤ 2^(n+β+8) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans (Int.natAbs_sub_le ..) (Nat.add_le_add bound
      (Nat.le_trans endAt (Nat.pow_le_pow_right (by decide) (by omega))))
  have fit : Data W (P₀ E J T) := Nat.le_trans (Kron.width_of_pow le) bits
  obtain ⟨s,a,sx,keep⟩ := fetch_eval rd.head.x left (rd.vals.left E)
    (j:=11) (by decide) (by decide) (by decide) (by omega) (last.down (by omega))
    (Nat.le_trans (Kron.width_of_pow lo) (by omega))
  obtain ⟨s',b,sy,save⟩ := fetch_eval ((keep 41 (by decide)).trans rd.head.y)
    ((keep 7 (by decide)).trans right) ((keep _ (by omega)).trans (rd.vals.right J))
    (j:=12) (by decide) (by decide) (by decide) (by omega) (last.down (by omega))
    (Nat.le_trans (Kron.width_of_pow hi) (by omega))
  have fr (j : Nat) (hj : j < 11 ∨ 12 < j) :=
    (save j (by omega)).trans (keep j (by omega))
  obtain ⟨t,c,tz,frame⟩ := fetch_eval ((fr 42 (by decide)).trans rd.head.z)
    ((fr 22 (by decide)).trans target) ((fr _ (by omega)).trans (rd.vals.target T))
    (j:=13) (by decide) (by decide) (by decide) (by omega) (last.down (by omega))
    (Nat.le_trans (Kron.width_of_pow endAt) (by omega))
  have acc := last.down (j:=11) (by omega)
  have add := Eval.binary .add (m:=t) acc acc (last.down (j:=12) (by omega))
    (Nat.le_trans (Kron.width_of_pow bound) (by omega))
    (by simp only [Bin.apply,frame 11 (by decide),frame 12 (by decide),sy,save 11 (by decide),sx])
  have sub := Eval.binary .sub (m:=write t 11 (X₀ E + Y₀ J)) acc acc
    (last.down (j:=13) (by omega)) fit (by simp [Bin.apply,write,tz,residualPayload])
  refine ⟨_,a.seq (b.seq (c.seq (add.seq sub))),write_same ..,fit,?_⟩
  intro j hj
  exact (write_other (by omega) _ _).trans ((write_other (by omega) _ _).trans
    ((frame j (by omega)).trans (fr j (by omega))))

def extract : Cmd := .seq read payload

def CorrectTag (n : Nat) (e : OrderK.Report) :=
  ∃ T J : Index n, Valid T J ∧ e = recipientTag (T,J)

theorem address_valid {V : Nat} (s : Tier.Plan n) (pos : 0 < V) (X Y Z : Table n)
    (d : Nat) (a : Mask.Addr s.D.bits) (he : e ∈ addressTags s pos X Y Z d a) :
    CorrectTag n e := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ((addressTags_perm s pos X Y Z d a).mem_iff.mp he)
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hl).1
  exact ⟨_,_,recipient_valid s.r x,rfl⟩

theorem extract_eval (rd : AxisK.Prepared β k q f g h ρ m) (hk : k ≤ β)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (field : m 4 = (mask F).val) (ptr : m 21 = a) (action : m 24 = (mask (D.D u)).val)
    (fst : m a = e.1) (snd : m (a+1) = e.2) (radix : m 28 = ↑(2^n : Nat))
    (valid : CorrectTag n e) (lo : 80 ≤ a) (last : Addr H W (a+2))
    (room : Addr H W (135*2^n)) (bits : 2*n+β+10 ≤ W) :
    ∃ t, Eval H W extract m t (45*n+42) ∧ t 21 = ↑(a+2 : Nat) ∧
      t 26 = ↑(cellIndex (tagLabel F e)) ∧ t 11 = value P₀ D u e ∧
      Data W (value P₀ D u e) ∧ (∀ j, safe j → t j = m j) := by
  obtain ⟨T,J,valid,rfl⟩ := valid
  change m a = 1+(T.val : Int) at fst
  rw [Int.add_comm] at fst
  obtain ⟨s,ev,next,target,left,right,key,keep⟩ := read_eval dim zero one two field ptr action
    fst snd radix valid lo last (by omega)
  have data := rd.transfer (t:=s) (fun j hj => keep j (by unfold safe; omega))
  obtain ⟨t,run,out,fit,save⟩ := payload_eval data hk left right target room (by omega)
  have eq : value P₀ D u (recipientTag (T,J)) = P₀ (donor D u (T,J)) J T := by
    simp only [value,decodeTag_recipientTag]
  rw [eq,show 45*n+42 = 45*n+34+8 by omega]
  refine ⟨_,ev.seq run,(save 21 (by decide)).trans next,?_,out,fit,
    fun j hj => (save j (by unfold safe at hj; omega)).trans (keep j hj)⟩
  rw [save 26 (by decide),key]
  obtain ⟨tval,jval⟩ := recipientTag_values (T,J)
  simp only [cellIndex,tagLabel,tagKey,tval,jval,Tier.Plan.keyIndex,
    Nat.mod_eq_of_lt T.isLt,Nat.mod_eq_of_lt (Nat.and_lt_two_pow J.val (mask F).isLt)]

end MSSC.RAM.Flow.MomentK
