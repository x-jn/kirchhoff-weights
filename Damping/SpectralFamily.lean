module

public import Damping.SpectralStitch
public import Damping.SpectralPacket
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Continuous profiles on a family of disjoint spectral windows

The spaces on different windows may have different sizes. Each carrier
has norm one. Summability is expressed in the uniform norm on a window,
and all finite-frequency weights use its actual upper endpoint.
-/

noncomputable section
namespace Damping.Clusters
open MeasureTheory Set Filter
open scoped Topology

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The data for a family of positive-frequency windows. This imposes
no lower spectral bound on the operator away from the windows. -/
structure Windows (ι : Type*) (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν) (ω : Y → ℝ) where
  meas : Measurable ω
  lo : ι → ℝ
  hi : ι → ℝ
  positive : ∀ i, 1 ≤ lo i
  ordered : ∀ i, lo i ≤ hi i
  disjoint : Pairwise (fun i j => Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j)))
  g : ι → H
  unit : ∀ i, ‖g i‖ = 1
  fixed : ∀ i, projection U ω meas (Icc (lo i) (hi i)) (g i) = g i

namespace Windows
variable {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} (S : Windows ι U ω)

abbrev cell (i : ι) := Icc (S.lo i) (S.hi i)
abbrev Profile := ∀ i, C(↥(S.cell i), ℝ)

theorem measurable_cell (i : ι) : MeasurableSet (S.cell i) := measurableSet_Icc

theorem freq_pos {i : ι} (x : ↥(S.cell i)) : 0 < x.val :=
  zero_lt_one.trans_le ((S.positive i).trans x.property.1)

def lift (i : ι) : C(↥(S.cell i), ℝ) →L[ℝ] H :=
  packetCLM U ω S.meas (S.g i) (S.ordered i)

def piece (f : S.Profile) (i : ι) := S.lift i (f i)
def total (f : S.Profile) := ∑' i, S.piece f i
def value (f : S.Profile) (i : ι) (y : Y) : ℝ :=
  f i (projIcc _ _ (S.ordered i) (ω y)) * U (S.g i) y
def coord (f : S.Profile) := stitch ω S.cell (S.value f)

theorem piece_fixed (f : S.Profile) (i : ι) :
    projection U ω S.meas (S.cell i) (S.piece f i) = S.piece f i :=
  projection_packetCLM U ω S.meas (S.g i) (S.ordered i)
    (S.measurable_cell i) (S.fixed i) _

theorem piece_bound (f : S.Profile) (i : ι) : ‖S.piece f i‖ ≤ ‖f i‖ := by
  simpa only [piece, lift, S.unit i, one_mul] using
    packetCLM_bound U ω S.meas (S.g i) (S.ordered i) (f i)

theorem projection_total {f : S.Profile} (hs : Summable (S.piece f)) (i : ι) :
    projection U ω S.meas (S.cell i) (S.total f) = S.piece f i :=
  projection_hasSum U ω S.meas S.measurable_cell S.disjoint (S.piece_fixed f) hs.hasSum i

theorem total_sq {f : S.Profile} (hs : Summable (S.piece f)) :
    HasSum (fun i => ‖S.piece f i‖^2) (‖S.total f‖^2) :=
  sq_norm_hasSum (fun i j hij => orthogonal_of_disjoint U ω S.meas (S.measurable_cell i)
    (S.measurable_cell j) (S.disjoint hij) (S.piece_fixed f i) (S.piece_fixed f j)) hs.hasSum

theorem coe_total [Countable ι] {f : S.Profile} (hs : Summable (S.piece f)) :
    ⇑(U (S.total f)) =ᵐ[ν] S.coord f := by
  apply stitch_hasSum U ω S.meas S.measurable_cell S.disjoint (S.piece_fixed f) hs.hasSum
  intro i
  filter_upwards [packetCLM_ae U ω S.meas (S.g i) (S.ordered i) (f i)] with y hy _
  exact hy

theorem coord_apply {f : S.Profile} {i : ι} {y : Y} (hy : ω y ∈ S.cell i) :
    S.coord f y = f i ⟨ω y,hy⟩ * U (S.g i) y := by
  rw [coord, stitch_of_mem ω S.disjoint _ hy, value, projIcc_of_mem _ hy]

/-- Local absolute convergence with all polynomial weights. -/
structure Rapid (J : Set ℝ) (f : ℝ → S.Profile) : Prop where
  cont : ∀ i, ContinuousOn (fun t => f t i) J
  bound : ∀ q : ℝ, 0 ≤ q → ∀ t ∈ J, ∃ b : ι → ℝ, Summable b ∧
    ∀ᶠ s in 𝓝[J] t, ∀ i, S.hi i ^ (2*q) * ‖f s i‖ ≤ b i

def weight (q : ℝ) (i : ι) : C(↥(S.cell i), ℝ) :=
  ⟨fun x => x.val ^ (2*q), continuous_subtypeVal.rpow_const
    (fun x => Or.inl (S.freq_pos x).ne')⟩

def weighted (q : ℝ) (f : S.Profile) : S.Profile := fun i => S.weight q i * f i

def powerTotal (q : ℝ) (f : S.Profile) := S.total (S.weighted q f)

theorem weighted_bound {q : ℝ} (hq : 0 ≤ q) (f : S.Profile) (i : ι) :
    ‖S.weighted q f i‖ ≤ S.hi i ^ (2*q) * ‖f i‖ := by
  have hi := zero_le_one.trans ((S.positive i).trans (S.ordered i))
  have h : ‖S.weight q i‖ ≤ S.hi i ^ (2*q) := by
    refine (ContinuousMap.norm_le _ (Real.rpow_nonneg hi _)).mpr fun x => ?_
    change ‖x.val ^ (2*q)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (S.freq_pos x).le _)]
    exact Real.rpow_le_rpow (S.freq_pos x).le x.property.2 (mul_nonneg zero_le_two hq)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

@[simp] theorem weighted_zero (f : S.Profile) : S.weighted 0 f = f := by
  funext i
  apply ContinuousMap.ext
  intro x
  change x.val ^ (2 * (0 : ℝ)) * f i x = f i x
  simp

theorem weighted_piece (q : ℝ) (f : S.Profile) (i : ι) :
    Spectral.Multiplies U (fun y => ω y ^ (2*q)) (S.piece f i)
      (S.piece (S.weighted q f) i) :=
  packetCLM_multiplies U ω S.meas (S.g i) (S.ordered i)
    (S.fixed i) (w := fun x => x ^ (2*q)) (k := S.weight q i) (fun _ => rfl) (f i)

variable {S} {J : Set ℝ} {f : ℝ → S.Profile} {q t : ℝ}

namespace Rapid

theorem power_bound (h : S.Rapid J f) (hq : 0 ≤ q) (ht : t ∈ J) :
    ∃ b : ι → ℝ, Summable b ∧
      ∀ᶠ s in 𝓝[J] t, ∀ i, ‖S.piece (S.weighted q (f s)) i‖ ≤ b i := by
  obtain ⟨b,hb,hb'⟩ := h.bound q hq t ht
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with s hs i
  exact (S.piece_bound _ _).trans ((S.weighted_bound hq _ _).trans (hs i))

variable [CompleteSpace H]

theorem power_summable (h : S.Rapid J f) (hq : 0 ≤ q) (ht : t ∈ J) :
    Summable (S.piece (S.weighted q (f t))) := by
  obtain ⟨b,hb,hb'⟩ := h.power_bound hq ht
  exact Summable.of_norm_bounded hb (hb'.self_of_nhdsWithin ht)

theorem summable (h : S.Rapid J f) (ht : t ∈ J) :
    Summable (S.piece (f t)) := by
  simpa only [weighted_zero] using h.power_summable (le_refl 0) ht

theorem power_continuous (h : S.Rapid J f) (hq : 0 ≤ q) :
    ContinuousOn (fun t => S.powerTotal q (f t)) J := by
  intro t ht
  obtain ⟨b,hb,hb'⟩ := h.power_bound hq ht
  refine tendsto_tsum_of_dominated_convergence
    (f := fun s i => S.piece (S.weighted q (f s)) i)
    (g := S.piece (S.weighted q (f t))) hb ?_ hb'
  intro i
  exact (S.lift i).continuous.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (h.cont i t ht))

theorem continuous (h : S.Rapid J f) : ContinuousOn (fun t => S.total (f t)) J := by
  simpa only [powerTotal, weighted_zero] using h.power_continuous (le_refl 0)

theorem multiplies [Countable ι] (h : S.Rapid J f) (hq : 0 ≤ q) (ht : t ∈ J) :
    Spectral.Multiplies U (fun y => ω y ^ (2*q)) (S.total (f t)) (S.powerTotal q (f t)) :=
  multiplies_hasSum U ω S.meas S.measurable_cell S.disjoint (S.piece_fixed _)
    (h.summable ht).hasSum (S.weighted_piece q _) (h.power_summable hq ht).hasSum

theorem inPower [Countable ι] (h : S.Rapid J f) (hq : 0 ≤ q) (ht : t ∈ J) :
    Spectral.InPower U ω q (S.total (f t)) :=
  ⟨_,h.multiplies hq ht⟩

end Rapid
end Windows
end Damping.Clusters
