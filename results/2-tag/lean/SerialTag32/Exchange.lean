import SerialTag32.Memory

/-! The serialized pair of stacks has a one-bit FIFO interface.
The controller obtains the encoded old head twice and supplies the new bit.
This is an identity for actual address masks, including the auxiliary writes. -/
namespace SerialTag32
namespace Memory
open Control

def exchange : List Mask := port touch (drop 10) ++ (wr.masks ++ finish.masks)

theorem exchange_step (t k a b r acc : Bool) (u w v : Bits)
    (hu : Ring.Size (a::u)) (hw : Ring.Size (b::w))
    (hv : Ring.Size (r::false::false::v)) :
    let x := capture k a b r
    play exchange (pack (mem t k (a::u) (b::w)) (r::false::false::v) (registers acc)) =
      pack (mem (t ^^ (!x)) (k ^^ x) (u ++ [b ^^ r]) (w ++ [r]))
        (v ++ [false,x,x]) (registers false) := by
  let x := capture k a b r
  have hc : implements (drop 10) (registers acc) x (registers x) false := by
    have h := truth false acc x 10 (by decide)
    rw [load] at h
    exact h
  have h := port_transfer touch (drop 10) (mem_high t k (a::u) (b::w)) r acc
    (false::false::v) hv x false (registers x) (port_input t k a b r u w hu hw) hc
  dsimp only at h
  rw [Bool.xor_false] at h
  unfold x at h
  rw [port_effect t k a b r _ u w hu hw] at h
  have len : Ring.Size (false :: false :: (v ++ [false])) := by
    simpa [Ring.Size] using hv
  dsimp only
  rw [exchange, play_append, h, List.cons_append, List.cons_append]
  have second := double_write x false
    (mem_high (t ^^ (!x)) (k ^^ x) (u ++ [b ^^ r]) (w ++ [r])) _ len
  simpa only [x, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
    List.cons_append, List.nil_append, Bool.false_and] using second

def stream (u w : Bits) : Bits := List.zipWith (· ^^ ·) u w ++ w

theorem receive (k a b r : Bool) :
    (capture k a b r ^^ k ^^ r) = (a ^^ b) ∧ (k ^^ capture k a b r) = (a ^^ b ^^ r) := by
  cases k <;> cases a <;> cases b <;> cases r <;> exact ⟨rfl,rfl⟩

theorem enqueue (a b r : Bool) (u w : Bits) (eq : u.length = w.length) :
    stream (a::u) (b::w) = (a ^^ b) :: (List.zipWith (· ^^ ·) u w ++ b :: w) ∧
    stream (u ++ [b ^^ r]) (w ++ [r]) =
      (List.zipWith (· ^^ ·) u w ++ b :: w) ++ [r] := by
  refine ⟨rfl, ?_⟩
  rw [stream, List.zipWith_append eq]
  simp [List.append_assoc]

/-- A fixed extraction from the observed bank words. -/
def readStream (data : List Cell) : Bits :=
  let u := (unpack 32768 data).tail ++ unpack 8192 data
  stream (Ring.decode u) (Ring.decode (unpack 2048 data))

theorem readStream_spec {t k : Bool} {u w : Bits} {extra : Banks}
    (hu : Ring.Size u) (hw : Ring.Size w) {data : List Cell}
    (he : ∀ d v, (d,v) ∈ mem t k u w ++ extra → unpack d data = v) :
    readStream data = stream u w := by
  unfold mem front at he
  let n := u.length - 1
  have ha := he 32768 (k :: (Ring.encode u).take n) (by simp [n])
  have hv := he 8192 ((Ring.encode u).drop n) (by simp [n])
  have hb := he 2048 (Ring.encode w) (by simp)
  unfold readStream
  rw [ha,hv,hb]
  simp only [List.tail_cons, List.take_append_drop, Ring.decode_encode _ hu,
    Ring.decode_encode _ hw]

end Memory
end SerialTag32
