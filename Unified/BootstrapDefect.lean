module

public import Unified.BootstrapOutput
public import Unified.RestoreEntries
public import Damping.ArcsLocalMark

@[expose] public section

/-!
# The pure output estimate from the actual passage

The physical parameter and the active input must both belong to the
domain in which the prescribed cut time is identified. Both bounds
come from the single local chart radius used to launch the trial.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Damping.Arcs

variable {p M : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D μ H T d ν R ρ C α m l K ψ : ℝ} {B : Fin 4 → Return}
    {y₀ : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y₀ T₀}
    {b : Values p} {hf : ∀ u, (P u).b.frame = CutFrame.frame u}
    {τ U : ℕ → ℝ} {ω δ : Label → ℝ} {box : c.Box} {runs : box.box → Run}

theorem Paired.defect
    (hp : c.Paired a R β H E ω δ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ν) (fun t : box.box => t.val) runs)
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ₀ D μ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hu : Arc.Uniform β E H T m ν d l K C ψ)
    (hx : c.BoxInputs a R α β E m H T d ν l ψ ω δ (localFreq a f g b) U 1 τ
      box (fun e i => signedPath P b hf (c.m.kind e) i.val))
    (hψ : (β+3)*ψ ≤ ρ) (hanchor : box.Anchored) (t : box.box) :
    Bootstrap.Defect c a R α β f g C b (signedCut P) U 1 t.val (runs t) := by
  intro e i j hj
  obtain ⟨x,v,hinput⟩ := hx.inputs e i j hj
  have hin := (hinput t).1
  obtain ⟨y,w,Y,V,S,S',hstep⟩ := hp.step hu t (c.matches_box hanchor t) hj hin
  have hβ := hstep.frozen.actual.beta.le
  have hq : dist (c.parameters β 1 t.val e i) (β,E) ≤ ρ := by
    have hparam := c.parameter_eq_of_pairs (β := β) (ε := 1) (z := t.val)
      e i rfl ((hp.launch t) _ (c.source_lt e hj)).2
    rw [← passive_union e] at hparam
    rw [hparam,hstep.stopped.toStartAt.parameter_eq hstep.energy,dist_eq_norm]
    exact (hin.near.parameter hin.band.lower hβ hu.radius.one).trans hψ
  have hz : ‖t.val.1 e i - signedPath P b hf (c.m.kind e) i.val‖ ≤ ρ := by
    have h₁ := hu.radius.pos.le
    have h₂ := (le_mul_of_one_le_left h₁ (by linarith only [hβ] : 1 ≤ β+3)).trans hψ
    apply (pi_norm_le_iff_of_nonneg (h₁.trans h₂)).mpr
    intro j
    have hj' := hin.near.active _ (c.retain_ne_input e i j)
    rw [ActiveSlots.pad_apply,ActiveSlots.pad_apply] at hj'
    exact hj'.trans h₂
  exact frozen_output ha hc hδ hd hsrc hτ hj hq hz (hp.launch t) hstep hu.bound.frozen α

end Kirchhoff.Unified.Stage.Restore.Clock
