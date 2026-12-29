import ClockSpectra.Independence
import ClockSpectra.FourAction
import ClockSpectra.Walk
import ClockSpectra.Dyadic

/-! The four-symbol theorem and minimum lengths for arbitrary physical words. -/
namespace ClockSpectra.Four

theorem translation_iff (w : List Letter) (m : Mask) :
    Realizes table (w.flatMap table) m ↔ pos w = 0 ∧ lights (sites w) = m := by
  rw [stream_iff]
  constructor
  · rintro ⟨_,h⟩
    have h₀ := h zero
    rw [tokens_action,power_nil] at h₀
    have he : lights (sites w) = m := by
      funext i
      simpa [add,zero] using congrFun h₀ i
    have hp := h pulse
    rw [tokens_action,he] at hp
    refine ⟨power_free ?_,he⟩
    funext i
    exact Bool.xor_left_inj.mp (congrFun hp i)
  · rintro ⟨hp,hm⟩
    obtain ⟨B,hB⟩ := tokens_bounded w
    exact ⟨⟨B,fun _ _ => hB _⟩,fun p => by rw [tokens_action,hp,power_zero,hm]⟩

theorem token_minimum (xs : List Int) (h : xs.Nodup) :
    Minimum (TokenLength table (lights xs)) (xs.length + 2 * radius xs) := by
  constructor
  · obtain ⟨w,hp,hs,hw⟩ := walk_upper xs h
    exact ⟨w,hw,(translation_iff ..).mpr ⟨hp,lights_perm hs⟩⟩
  · rintro _ ⟨w,rfl,hw⟩
    obtain ⟨hp,hs⟩ := (translation_iff ..).mp hw
    have perm := lights_unique (sites_nodup w) h hs
    rw [← perm.length_eq,← radius_perm perm]
    exact walk_lower w hp

/-- The cost counts the first bit, two copies of every toggle and four
copies of each edge in the smallest interval containing the support and zero. -/
theorem minimum_length (a : Bool) (xs : List Int) (h : xs.Nodup) :
    Minimum (ProgramLength table (prepend a (lights xs)))
      (a.toNat + 2 * xs.length + 4 * radius xs) := by
  rw [minimum_with_eraser (P := table) (e := Letter.e) rfl]
  exact ⟨_,by omega,token_minimum xs h⟩

theorem spectrum_iff (m : Mask) : spectrum table m ↔ Dyadic m := by
  have self : prepend (m 0) (shift m) = m := by funext i; cases i <;> rfl
  constructor
  · intro hm
    obtain ⟨_,w,_,hw⟩ := (suffix_member_iff table (shift m)).mp ⟨m,hm,rfl⟩
    have he := ((translation_iff ..).mp hw).2
    have hd := (dyadic_iff (shift m)).mpr ⟨_,sites_nodup w,he⟩
    exact self ▸ (dyadic_prepend (m 0) (shift m)).mpr hd
  · intro hd
    have h := (dyadic_prepend (m 0) (shift m)).mp (self.symm ▸ hd)
    obtain ⟨xs,hx,he⟩ := (dyadic_iff _).mp h
    have g := (minimum_length (m 0) xs hx).1
    rw [he,self] at g
    exact (spectrum_iff_length ..).mpr ⟨_,g⟩

theorem four_symbols :
    (∀ m, spectrum table m ↔ Dyadic m) ∧
    ∀ a xs, xs.Nodup → Minimum (ProgramLength table (prepend a (lights xs)))
      (a.toNat + 2 * xs.length + 4 * radius xs) :=
  ⟨spectrum_iff,minimum_length⟩

end ClockSpectra.Four
