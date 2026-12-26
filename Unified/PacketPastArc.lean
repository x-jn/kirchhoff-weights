module

public import Damping.SpectralTrialControl
public import Weights.ClusterControls
public import Weights.ClusterTrialCompare

@[expose] public section

/-!
# Corrected fast energy on true packet trajectories

The two derivatives are integrals against the spectral measures.
Only the coefficient is extended outside the window. All derivative
identities are needed on the closed segment ending at the true stop.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Weights.Cluster
open Damping.Transfer

variable {σ : Type} {p N : ℕ} [NeZero p] {c : Clock σ p N}
    {D : support N → Param} {r : support N → ℝ}
    {ν : ∀ j, Measure (Band (D j) (r j))} [∀ j, IsProbabilityMeasure (ν j)]
    {g : c.PacketSystem D r ν} {X : Type*} [TopologicalSpace X] {f : X → c.Path}
    {k : X → ℕ → Packets D r → ℝ} {L : ℕ → support N → ℝ}
    {H B C M : ℝ} {i : ℕ}

def fastArc (g : c.PacketSystem D r ν) (z : c.Path) (κ : ℕ → Packets D r → ℝ)
    (i : ℕ) : Arc where
  duration := g.phaseTime z κ i
  c := g.phaseField z κ i
  g t := flux ν (phase D r (g.ρ i)) (g.arc z κ i t)
  h t := curvature ν g.β (phase D r (g.ρ i)) (g.arc z κ i t)

def Moments (g : c.PacketSystem D r ν) (H : ℝ) (L : ℕ → support N → ℝ) :=
  ∀ i < c.N, ∀ j, ∀ᵐ x ∂ν j,
    (phase D r (g.ρ i) j x).1^2 ≤ H + excess (L i) j ∧
    |(phase D r (g.ρ i) j x).2| ≤ 2*|(phase D r (g.ρ i) j x).1|

theorem Trials.fast_valid (q : g.Trials f k L H B C) (x : X) (hi : i < c.N)
    (h : g.Moments H L)
    (hb : Damping.Arcs.ceiling H ≤ M) (ht : g.T ≤ M)
    (hc : 2*(Damping.Arcs.ceiling H+1)*Damping.Arcs.ceiling H ≤ M)
    {v : ℝ} (hv : v^2 ≤ (2*M)⁻¹) :
    (g.fastArc (f x) (k x) i).Valid M v := by
  have hd := g.phaseTime_mem (f x) (k x) i
  have hsub : (g.fastArc (f x) (k x) i).interval ⊆ Icc 0 g.T :=
    Icc_subset_Icc_right hd.2
  have hp := (q.window x).profile i hi
  have hz := (c.packetPath (f x) (k x)).trajectory_solves g.elastic g.damping g.time
    (c.marked g.start) g.θ i
  have he := q.trial_energy x hi
  have hw := q.trial_load x hi
  have hf := q.phaseControl x hi
  have hn := hf.enlarge hb
  have h1 := hn.one
  have h2 : 2 ≤ M := by nlinarith only [hc,hf.one]
  have hm := hn.pos
  refine ⟨hd.1,hd.2.trans ht,g.phaseField_continuous _ _ i,?_,?_,?_,?_,?_,?_⟩
  · intro t hu
    exact ((hz.coefficient_deriv (hsub hu)).mono hsub).congr_of_mem
      (fun _ hs => Damping.Arcs.extend_eq
        ((c.packetPath (f x) (k x)).fieldValue g.elastic g.damping g.time
          (c.marked g.start) g.θ i) (hsub hs)) hu
  · exact fun _ hu => (hz.flux_deriv (hsub hu)).mono hsub
  · intro t hu
    have hs := hsub hu
    apply le_trans _ hb
    exact (hp.flux_bound ((hz.energy_le hp.damp hs).trans he)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((hp.load_bound hz he hw hs).trans hw))
        hp.pos.le)
  · intro t hu
    exact (hp.curvature_bound hz he hw (fun j => (h i hi j).mono fun _ u => u.1)
      (fun j => (h i hi j).mono fun _ u => u.2) (hsub hu)).trans hc
  · intro t hu
    have hq : M⁻¹^2 ≤ (2*M)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (by nlinarith only [h2])
    have ha : M⁻¹ ≤ g.phaseField (f x) (k x) i t :=
      (inv_le_iff_one_le_mul₀ hm).mpr (by rw [mul_comm]; exact hn.lower _ (hsub hu))
    have hdv : (2*M)⁻¹ + (2*M)⁻¹ = M⁻¹ := by field_simp; ring
    exact (le_sub_iff_add_le.mpr ((add_le_add hq hv).trans (hdv.trans_le ha)))
  · intro t hu
    exact (sub_le_self _ (sq_nonneg v)).trans
      ((hn.upper _ (hsub hu)).trans (by nlinarith only [h1]))

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
