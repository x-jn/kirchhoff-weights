module

public import Damping.FrictionEnergy
public import Damping.FrictionEndpoint

@[expose] public section

/-!
# The same energy in both normalizations

Both the kinetic term and the friction loss are evaluated on the actual
field. Time rescaling cancels the positive mass in the kinetic term.
-/

noncomputable section
open Set Filter MeasureTheory Kirchhoff Kirchhoff.Dirichlet
open scoped Topology ContDiff

namespace Damping.Friction

open Damping.String

variable {ε T t : ℝ} {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}
  {w : ℝ → ℝ → ℝ} {x y : StringSpace} {U V D B A W : ℝ → StringSpace}

def kinetic (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, velocity w t x ^ 2

def massEnergy (ε : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ε * kinetic w t + strain (w t) + strain (w t) ^ 2 / 2

theorem energy_change_time (he : 0 < ε)
    (hs : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (ht : t ∈ Ico 0 (Real.sqrt ε * T)) :
    massEnergy ε (wave (posAt (speed ε) u)) t = doubledEnergy (wave u) (speed ε * t) := by
  have hk : ε * speed ε ^ 2 = 1 := by
    rw [speed, inv_pow, Real.sq_sqrt he.le, mul_inv_cancel₀ he.ne']
  unfold massEnergy kinetic doubledEnergy
  rw [wave_posAt]
  simp_rw [velocity_change_time he hs hu hv ht, mul_pow]
  rw [integral_const_mul, ← mul_assoc, hk, one_mul]

theorem DirichletStrong.energy_eq_field
    (h : DirichletStrong ε (Ico 0 T) x y U V W D B A)
    {f g : ℝ → ℝ} (hw : ClassicalString ε T w f g) (ht : t ∈ Ico 0 T)
    (hu : U t =ᵐ[stringMeasure] w t) (hv : V t =ᵐ[stringMeasure] velocity w t) :
    kinetic w t = ‖V t‖^2 ∧ massEnergy ε w t = physicalEnergy ε V D t := by
  obtain ⟨P,Q,hPQ⟩ := hw.powers
  obtain ⟨hp,hq⟩ := hPQ t ht
  have hu' : P t 0 = U t := Lp.ext (hp.1.trans hu.symm)
  have hv' : Q t 0 = V t := Lp.ext (hq.1.trans hv.symm)
  have hd : P t (1/2) = D t := by
    have h' := hp.2 (1/2) (by norm_num)
    rw [hu'] at h'
    exact h'.singleValued (h.graphs t ht).1
  have hkin : kinetic w t = ‖V t‖^2 := by rw [kinetic,hq.integral_sq,hv']
  have hc : ContDiffOn ℝ 2 (w t) (Icc 0 Real.pi) :=
    (hw.smooth.of_le (by norm_num : (2:ℕ∞ω) ≤ ∞)).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩
  obtain ⟨h₀,hπ⟩ := hw.boundary t ht
  exact ⟨hkin, by rw [massEnergy,hkin,strain_eq_normSq hc h₀ hπ,
    hp.normSq_eq (by norm_num : (0:ℝ) ≤ 1/2),hd,physicalEnergy]⟩

theorem Obstruction.energy_balance (h : Obstruction ε T x y w)
    (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (kinetic w) volume 0 t ∧
    massEnergy ε w t + 2 * (∫ s in (0:ℝ)..t, kinetic w s) = massEnergy ε w 0 := by
  obtain ⟨U,hU,hr⟩ := h.strong
  obtain ⟨D,A,hd⟩ := hU.dirichlet (uniqueDiffOn_Ico 0 T)
  have he (r : ℝ) (hr' : r ∈ Ico 0 T) :=
    hd.energy_eq_field h.classical hr' (hr r hr').1 (hr r hr').2
  have hc : ContinuousOn (derivWithin U (Ico 0 T)) (Ico 0 T) :=
    fun r hr' => (hd.dV r hr').continuousWithinAt
  have hk : ContinuousOn (kinetic w) (Ico 0 T) :=
    (hc.norm.pow 2).congr (fun r hr' => (he r hr').1)
  have hs : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  refine ⟨ContinuousOn.intervalIntegrable_of_Icc ht.1 (hk.mono hs), ?_⟩
  have hi : (∫ r in (0:ℝ)..t, kinetic w r) =
      ∫ r in (0:ℝ)..t, ‖derivWithin U (Ico 0 T) r‖^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr' => (he r (hs hr')).1
  rw [(he t ht).2, (he 0 hd.start).2,hi]
  exact hd.energy_balance ordConnected_Ico hd.start ht ht.1

end Damping.Friction
