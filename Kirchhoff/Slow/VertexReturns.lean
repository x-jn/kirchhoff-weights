module

public import Kirchhoff.Slow.CutItinerary
public import Kirchhoff.Cascade.MarkedDiagonal
public import Kirchhoff.Cascade.MarkedFrames

@[expose] public section

/-!
# The actual internal returns at the marked vertices

The prescribed phases lie strictly inside the doubled words. Applying
the signed section conjugacy at those phases proves hyperbolicity of the
actual internal derivative, in the independent physical pair. A local
continuation agrees with the symbolic orbit at the nearby frequencies.
-/

noncomputable section

namespace Kirchhoff.Slow.Chain.Pattern

open Itinerary Cascade Certificate Certificate.Symbolic Modal Modal.Mark Planar
open Cascade.Factors Cascade.MarkTemplates Filter Set
open scoped Topology ContDiff

variable {w : AllRows} {ε : ℝ} {x : Fin 4 → ℤ → Plane}

theorem Vertices.profile_period (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4) :
    Nearby.profilePeriod (code w ε i) (hits w ε i) (freq ε i) =
      fullTime (freq ε i) (x i) (hits w ε i) := by
  have hs := hx.shadow hw i
  rw [Nearby.profilePeriod_eq hs.path (hw.ready i).tested hs.code, hx.entry hw i, hs.doubled_duration]

namespace Marks

variable (M : Marks w ε x)

theorem physical_mem (i : Fin 4) : M.physical i ∈ sectionSet (1/2000) (1001/2000) 0 := by
  rw [M.physical_eq]
  exact M.section_mem _ (mem_of_mem_nhds (M.near i))

theorem physical_phase (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4) :
    M.physical i =
      reflectPairs (M.e i) (Nearby.atPhase (code w ε i) (freq ε i) (M.phaseTime i)) := by
  rw [Nearby.atPhase, hx.entry hw i]
  rfl

theorem phase_interior (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4) :
    M.phaseTime i ∈ Ioo 0 (Nearby.profilePeriod (code w ε i) (hits w ε i) (freq ε i)) := by
  rw [hx.profile_period hw i]
  have ht := M.phaseTime_mem i
  refine ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩
  have hz := M.physical_mem i
  rw [M.physical_phase hx hw] at hz
  have he := Nearby.SignedProfileAt.zero_of_reflected (M.unit i) hz.1
  intro h
  rw [← h, Nearby.x_zero] at he
  exact (Nearby.entry_inBox (path w ε i) (hw.ready i).tested).x_pos.ne' he

/-- A supplementary high-mode reflection does not change the period.
The returned derivative is hyperbolic in the original physical pair. -/
theorem signed_saddle (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4)
    {u : Fin 2 → ℝ} (hu : ∀ j, u j ^ 2 = 1) (hu₀ : u 0 = 1) {b : Return}
    (hb : (Nearby.settings (freq ε i), read 0 (reflectPairs u (M.physical i))) ∈ b.source)
    (hT : b.time (Nearby.settings (freq ε i), read 0 (reflectPairs u (M.physical i))) =
      fullTime (freq ε i) (x i) (hits w ε i)) :
    Hyperbolic.Saddle (Nearby.markedLinear b (freq ε i) (read 0 (reflectPairs u (M.physical i)))) := by
  have hs := hx.shadow hw i
  have hsign (j : Fin 2) : (u * M.e i) j ^ 2 = 1 := by
    rw [Pi.mul_apply, mul_pow, hu, M.unit, one_mul]
  have hz := SignLifts.section_reflect hu hu₀ (M.physical_mem i)
  rw [M.physical_phase hx hw, ← reflect_mul] at hz hb hT ⊢
  rw [← hx.profile_period hw] at hT
  exact (Nearby.SignedProfileAt.monodromy hsign hs.path (hw.ready i).positive
    (hw.ready i).tested hs.pos hs.code hz hb hT).1

theorem signed_internal (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4)
    {u : Fin 2 → ℝ} (hu : ∀ j, u j ^ 2 = 1) (hu₀ : u 0 = 1) {b : Return}
    (hb : (Nearby.settings (freq ε i), read 0 (reflectPairs u (M.physical i))) ∈ b.source)
    (hT : b.time (Nearby.settings (freq ε i), read 0 (reflectPairs u (M.physical i))) =
      fullTime (freq ε i) (x i) (hits w ε i)) :
    let q : MarkTemplates.Point := (Nearby.settings (freq ε i), read 0 (reflectPairs u (M.physical i)))
    MarkedFrames.Block (b.internalBlock q ⟨1, by decide⟩) := by
  intro q
  have hf : ∀ j, q.1.2 j ≠ 0 := fun j => ((hw.ready i).positive j).ne'
  have hi : ∀ j : {k : Fin 2 // k ≠ 0}, j = ⟨1, by decide⟩ := by
    rintro ⟨j,hj⟩
    fin_cases j <;> first | rfl | exact absurd rfl hj
  have ha := b.internalBlock_area hb hf _ hi
  have hs : Hyperbolic.Saddle (b.internalBlock q ⟨1, by decide⟩) :=
    M.signed_saddle hx hw i hu hu₀ hb hT
  exact ⟨ha, ha.trace_of_saddle hs⟩

/-- The source branch retained in the continuation has the required
point on the signed symbolic orbit, and the exact complete word time. -/
theorem nominal_return (i : Fin 4) :
    let q : MarkTemplates.Point := (Nearby.settings (freq ε i), read 0 (M.physical i))
    q ∈ (M.B i).source ∧ (M.B i).time q = fullTime (freq ε i) (x i) (hits w ε i) ∧
      (M.B i).map q = q.2 ∧ ((M.B i).sectionDerivative q).IsInvertible := by
  have h := M.branch (vertexKey ε i) (mem_of_mem_nhds (M.near i))
  have hf : (vertexKey ε i).2 = freq ε i := freq_key ε i
  have hi : (vertexKey ε i).1 = i := key_nominal_fst ..
  dsimp only at h
  rw [hf, hi, ← M.physical_eq i, (M.nominal i).1] at h
  exact h

theorem internal (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4) :
    let q : MarkTemplates.Point := (Nearby.settings (freq ε i), read 0 (M.physical i))
    MarkedFrames.Block ((M.B i).internalBlock q ⟨1, by decide⟩) := by
  have hone : reflectPairs 1 (M.physical i) = M.physical i := by ext j <;> simp [reflectPairs]
  have h := M.nominal_return i
  simpa only [hone] using M.signed_internal hx hw i (u := 1) (by simp) rfl (b := M.B i)
    (by rw [hone]; exact h.1) (by rw [hone]; exact h.2.1)

open Nearby.SignedProfileAt

/-- Continue the very same physical crossing on the nearby coded
trajectory. The point on the return branch is unique within its patch. -/
theorem branch_profile (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4) :
    ∃ f : (M.B i).Family, ∃ S : Nearby.Freq → ℝ, S (freq ε i) = M.phaseTime i ∧
      ∀ᶠ h in 𝓝 (freq ε i),
        Nearby.SignedProfileAt (M.e i) (code w ε i) (hits w ε i) f S h := by
  let q : MarkTemplates.Point := (Nearby.settings (freq ε i), read 0 (M.physical i))
  obtain ⟨hsrc, hT, hfix, hi⟩ := M.nominal_return i
  have hker : ∀ z, fderiv ℝ ((M.B i).flight q.1) q.2 z = z → z = 0 := by
    intro z hz
    apply hi.injective
    rw [map_zero, (M.B i).sectionDerivative_apply hsrc]
    exact sub_eq_zero.mpr hz
  obtain ⟨f, hf, hq, _⟩ := Branch.exists_family hsrc hfix hker
  have hp := path w ε i
  have hh := (hw.ready i).positive
  have ht := (hw.neighborhoods i).mono (fun _ hr => hr.tested)
  have hz := M.physical_mem i
  rw [M.physical_phase hx hw] at hz
  obtain ⟨S,hS,hcross⟩ := select_shift (M.unit i) hp hh ht hz
  have hs : S (freq ε i) ∈ Ioo 0 (Nearby.profilePeriod (code w ε i) (hits w ε i) (freq ε i)) :=
    hS.symm ▸ M.phase_interior hx hw i
  have hw' : Nearby.profilePeriod (code w ε i) (hits w ε i) (freq ε i) ∈ (M.B i).window := by
    rw [hx.profile_period hw i, ← hT]
    exact (M.B i).time_mem _ hsrc
  have hpatch : (params (M.e i) (code w ε i) (freq ε i) (S (freq ε i))).2 ∈ f.patch := by
    rw [hS]
    change read 0 _ ∈ f.patch
    rw [← M.physical_phase hx hw]
    exact hq
  have hd := hcross.self_of_nhds.1
  have hq' : ContinuousAt (fun h => (params (M.e i) (code w ε i) h (S h)).2) (freq ε i) :=
    ((contDiff_read (0 : Fin 2) ∞).contDiffAt.comp _
      ((Nearby.SignedPhase.contDiff_reflect (M.e i)).contDiffAt.comp _
        (Nearby.atPhase_smooth hp (hh 0) ht hd))).continuousAt
  have hdT := (Nearby.profilePeriod_smooth hp (hh 0) ht (hits w ε i)).continuousAt
  refine ⟨f, S, hS, ?_⟩
  filter_upwards [Nearby.nearby_positive hh, ht, hcross,
    Nearby.settings_smooth.continuous.continuousAt.eventually (f.open_base.eventually_mem hf),
    hq'.eventually (f.open_patch.eventually_mem hpatch),
    hdT.eventually ((M.B i).isOpen_window.eventually_mem hw'),
    hd.continuousAt.eventually (lt_mem_nhds hs.1), hd.continuousAt.eventually_lt hdT hs.2]
    with h hh' ht' ⟨hd', hz'⟩ hbase hpoint hwindow hpos hlt
  exact of_crossing (M.unit i) hp hh' ht' (hw.hits_pos i) (Pattern.periodic w ε i)
    hbase hpoint hz' hwindow ⟨hpos,hlt⟩ hd'

/-- Near each nominal key, the data used for the cut and the actual
signed symbolic return give literally the same modal state and time. -/
theorem profile_near (hx : Vertices w ε x) (hw : Prepared w ε) (i : Fin 4) :
    ∃ f : (M.B i).Family, ∃ S : Nearby.Freq → ℝ, S (freq ε i) = M.phaseTime i ∧
      ∀ᶠ h in 𝓝 (freq ε i), (i,h) ∈ M.V ∧
        Nearby.SignedProfileAt (M.e i) (code w ε i) (hits w ε i) f S h ∧
        M.y (i,h) = reflectPairs (M.e i) (Nearby.atPhase (code w ε i) h (S h)) ∧
        M.T (i,h) = Nearby.profilePeriod (code w ε i) (hits w ε i) h := by
  obtain ⟨f,S,hS,hnear⟩ := M.branch_profile hx hw i
  have hi : vertexKey ε i = (i, freq ε i) :=
    Prod.ext (key_nominal_fst ..) (freq_key ε i)
  have h₀ := M.near i
  rw [hi] at h₀
  have hpatch : read 0 (M.y (i, freq ε i)) ∈ f.patch := by
    have hn := hnear.self_of_nhds
    rw [← hi, ← M.physical_eq, M.physical_phase hx hw, ← hS, ← hn.start_eq,
      Modal.Mark.start, read_lift]
    exact f.point_mem _ hn.base
  have hc : ContinuousAt (fun h : Nearby.Freq => (i,h)) (freq ε i) :=
    continuousAt_const.prodMk continuousAt_id
  have hq := (contDiff_read (0 : Fin 2) 1).continuous.continuousAt.comp
    ((M.continuous.continuousAt h₀).comp hc)
  refine ⟨f,S,hS,?_⟩
  filter_upwards [hnear, hc.eventually h₀, hq.eventually (f.open_patch.eventually_mem hpatch)]
    with h hn hv hp
  have hb := M.branch (i,h) hv
  have he : f.point (Nearby.settings h) = read 0 (M.y (i,h)) :=
    (f.unique _ hn.base _ hp).mp hb.2.2.1
  refine ⟨hv, hn, ?_, ?_⟩
  · rw [← hn.start_eq, he]
    exact (lift_read (M.section_mem _ hv)).symm
  · have ht := hn.period
    rw [he] at ht
    exact hb.2.1.symm.trans ht

end Marks

end Kirchhoff.Slow.Chain.Pattern
