module

public import Damping.SpectralFamily
public import Damping.EnergyRepresented
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Energy along convergent families of spectral packets

At a fixed time the approximants are zero on labels that have not been
introduced yet. They need only converge label by label in the uniform
norm, with a summable majorant for the scaled displacement and velocity.
The approximating family can be a diagonal subsequence.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.SpectralTail

open Damping.Spectral Damping.Clusters Damping.Local Damping.Energy

variable {H Y ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace Y] {ν : Measure Y} {ω : Y → ℝ}
  {F : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {S : Windows ι F ω}
  {l : Filter α} [l.NeBot] {J : Set ℝ} {β t T E δ : ℝ}

theorem profile_limit {X : α → S.Profile} {x : S.Profile} {b : ι → ℝ}
    (hb : Summable b)
    (hX : ∀ i, Tendsto (fun n => X n i) l (𝓝 (x i)))
    (hB : ∀ᶠ n in l, ∀ i, ‖X n i‖ ≤ b i) :
    Summable (S.piece x) ∧ (∀ᶠ n in l, Summable (S.piece (X n))) ∧
      Tendsto (fun n => S.total (X n)) l (𝓝 (S.total x)) := by
  have hp (i : ι) : Tendsto (fun n => S.piece (X n) i) l (𝓝 (S.piece x i)) :=
    ((S.lift i).continuous.tendsto _).comp (hX i)
  have hP : ∀ᶠ n in l, ∀ i, ‖S.piece (X n) i‖ ≤ b i :=
    hB.mono fun n hn i => (S.piece_bound _ _).trans (hn i)
  exact ⟨Summable.of_norm_bounded hb fun i =>
      le_of_tendsto (hp i).norm (hP.mono fun _ hn => hn i),
    hP.mono fun _ hn => Summable.of_norm_bounded hb hn,
    tendsto_tsum_of_dominated_convergence (f := fun n => S.piece (X n))
      (g := S.piece x) hb hp hP⟩

/-- Both coordinates have already been put in energy variables. -/
def packetEnergy (S : Windows ι F ω) (β : ℝ) (x z : S.Profile) : ℝ :=
  ‖S.total z‖ ^ 2 + (β * ‖S.total x‖ ^ 2 + (‖S.total x‖ ^ 2) ^ 2 / 2)

theorem packetEnergy_limit {X Z : α → S.Profile} {x z : S.Profile} {b : ι → ℝ}
    (β : ℝ) (hb : Summable b)
    (hX : ∀ i, Tendsto (fun n => X n i) l (𝓝 (x i)))
    (hZ : ∀ i, Tendsto (fun n => Z n i) l (𝓝 (z i)))
    (hB : ∀ᶠ n in l, ∀ i, ‖X n i‖ ≤ b i ∧ ‖Z n i‖ ≤ b i) :
    Summable (S.piece x) ∧ Summable (S.piece z) ∧
    (∀ᶠ n in l, Summable (S.piece (X n)) ∧ Summable (S.piece (Z n))) ∧
    Tendsto (fun n => packetEnergy S β (X n) (Z n)) l (𝓝 (packetEnergy S β x z)) := by
  obtain ⟨hx,hx',hU⟩ := profile_limit (S := S) hb hX (hB.mono fun _ hn i => (hn i).1)
  obtain ⟨hz,hz',hV⟩ := profile_limit (S := S) hb hZ (hB.mono fun _ hn i => (hn i).2)
  have hQ := hU.norm.pow 2
  exact ⟨hx,hz,hx'.and hz',(hV.norm.pow 2).add
    ((hQ.const_mul β).add ((hQ.pow 2).div_const 2))⟩

variable [Countable ι] {f z : ℝ → S.Profile}

theorem packetEnergy_eq_total (hf : S.Rapid J f) (hz : S.Rapid J z) (ht : t ∈ J) (β : ℝ) :
    packetEnergy S β (S.weighted (1/2) (f t)) (z t) =
      total ν ω (fun r => β+r) (S.coord (f t)) (S.coord (z t)) := by
  have hX := hf.multiplies (q := 1/2) (by norm_num) ht
  norm_num at hX
  have hx : ‖S.powerTotal (1/2) (f t)‖ ^ 2 = strain ν ω (S.coord (f t)) := by
    unfold strain
    apply norm_sq_represented F.norm_map
    filter_upwards [S.coe_total (hf.summable ht), hX] with y hy hy'
    rw [hy', hy]
  have hv := norm_sq_represented F.norm_map (S.coe_total (hz.summable ht))
  rw [total, potential_affine]
  exact congrArg₂ (· + ·) hv (congrArg (fun w => β * w + w ^ 2 / 2) hx)

/-- It suffices that each fixed time eventually lies before the end of
the approximants. The dominating sequence can depend on the time. -/
theorem retention_of_packets
    (hf : S.Rapid (Ico 0 T) f) (hz : S.Rapid (Ico 0 T) z) (hT : 0 < T)
    {X Z : α → ℝ → S.Profile}
    (hX : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => X n t i) l (𝓝 (S.weighted (1/2) (f t) i)))
    (hZ : ∀ t ∈ Ico 0 T, ∀ i, Tendsto (fun n => Z n t i) l (𝓝 (z t i)))
    (hB : ∀ t ∈ Ico 0 T, ∃ b : ι → ℝ, Summable b ∧
      ∀ᶠ n in l, ∀ i, ‖X n t i‖ ≤ b i ∧ ‖Z n t i‖ ≤ b i)
    (hinit : ∀ᶠ n in l, packetEnergy S β (X n 0) (Z n 0) = E)
    (hret : ∀ t ∈ Ico 0 T, ∀ᶠ n in l, E - δ ≤ packetEnergy S β (X n t) (Z n t)) :
    total ν ω (fun s => β+s) (S.coord (f 0)) (S.coord (z 0)) = E ∧
    ∀ t ∈ Ico 0 T, E - δ ≤ total ν ω (fun s => β+s) (S.coord (f t)) (S.coord (z t)) := by
  have hl (t : ℝ) (ht : t ∈ Ico 0 T) :
      Tendsto (fun n => packetEnergy S β (X n t) (Z n t)) l
        (𝓝 (total ν ω (fun s => β+s) (S.coord (f t)) (S.coord (z t)))) := by
    obtain ⟨b,hb,hb'⟩ := hB t ht
    rw [← packetEnergy_eq_total hf hz ht]
    exact (packetEnergy_limit (S := S) (X := fun n => X n t) (Z := fun n => Z n t)
      β hb (hX t ht) (hZ t ht) hb').2.2.2
  refine ⟨tendsto_nhds_unique (hl 0 (left_mem_Ico.mpr hT)) ?_,
    fun t ht => ge_of_tendsto (hl t ht) (hret t ht)⟩
  exact tendsto_const_nhds.congr' (hinit.mono fun _ hn => hn.symm)

end Damping.SpectralTail
