module

public import Unified.InverseRerun
public import Unified.InverseIdealOutput
public import Unified.InverseMeasurement
public import Unified.RestorePadded

@[expose] public section

/-!
# Mixed comparison for a single physical step of the prefix

The old and new active inputs are compared at the very same nominal
pair. The trial parameter shift is charged only when the passive and
energy variables change.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Weights.Inverse Damping.Arcs

variable {p M : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ₀ D μ H T d ν R ρ C α m l K ψ B₀ ε w A : ℝ} {B : Fin 4 → Return}
    {y₀ : Key → MarkTemplates.Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y₀ T₀}
    {b : Values p} {hf : ∀ u, (P u).b.frame = CutFrame.frame u}
    {τ τ' U : ℕ → ℝ} {ω δ : Label → ℝ} {box : c.Box} {runs : box.box → Run}
    {z : c.before.Path} {r : Run} {e : Fin (M+1)} {i j : c.Time e}

theorem Paired.previous_outputs
    (hp : c.Paired a R β H E ω δ (localFreq a f g b) U 1 (fun _ => T) τ
      (fun _ => d) (fun _ => ν) (fun t : box.box => t.val) runs)
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ₀ D μ b hf)
    (hδ : 0 < δ₀) (hd : d ≤ δ₀) (hsrc : Sources P b hf ρ) (hτ : c.Centers P b hf τ)
    (hu : Arc.Uniform β E H T m ν d l K C ψ)
    (hx : c.BoxInputs a R α β E m H T d ν l ψ ω δ (localFreq a f g b) U 1 τ
      box (fun e i => signedPath P b hf (c.m.kind e) i.val))
    (hψ : ψ ≤ ρ) (hanchor : box.Anchored) (t : box.box)
    (ho : Arc.Precision β E H T m ν C ψ ε)
    (hb : Arc.moveCost H T m ν * (A+1) ≤ B₀)
    (hz : c.before.Matches z) (hs : c.before.Small α z)
    (he : e.val < M) (hj : j.val = i.val+1)
    (henergy : |c.before.energyAt z (c.stamp e i) - E| ≤ ψ)
    (ht : τ' (c.stamp e i) = τ (c.stamp e i))
    (hq : z.1 ⟨e.val,he⟩ i = box.Y₀ e i)
    (hr : c.before.Companion a R β H E ω δ (localFreq a f g b) U 1
      (fun _ => T) τ' (fun _ => d) (fun _ => ν) z ⟨e.val,he⟩ i j
      (r.x (c.stamp e i)) (r.v (c.stamp e i)) (r.D (c.stamp e i)))
    (hw : 0 ≤ w)
    (hlevel : |c.energyAt t.val (c.stamp e i) - c.before.energyAt z (c.stamp e i)| ≤ A * w)
    (hdist : distance (passive (M+1) e.val) (arcCost a R e.val)
      (c.posAt β 1 t.val (c.stamp e i)) (c.velAt β 1 t.val (c.stamp e i))
      (c.before.posAt β 1 z (c.stamp e i)) (c.before.velAt β 1 z (c.stamp e i)) ≤ w) :
    let k := c.m.kind e
    let v := activeParameter a f g b k (β,E)
    let scale := UniformInverse.Profile.weight α (Wiring.external I k) i.val
    ∃ Z : UniformInverse.Space (S k),
      ObservedPair scale (t.val.1 e i) (c.activeOut (runs t) e i) Z (w * B₀) ∧
      Observed ((signedCut P k).F v i.val)
        (fun j => rowTransfer (signedCut P k) (CutFrame.axis (phase k)) (Cut.tag i.val) j v)
        scale (box.Y₀ e i) (t.val.1 e i) (c.activeOut r e i) Z ε := by
  intro k v scale
  obtain ⟨x,u,hinput⟩ := hx.padded hz hs he hj henergy ht hq hr
  obtain ⟨p,_,p'',p',Y,V,s,q'⟩ := hinput t
  obtain ⟨y,w₁,Y₁,V₁,S₁,S₂,hstep⟩ := hp.step hu t (c.matches_box hanchor t) hj p
  rw [c.read_output _ e hj,c.read_output _ e hj]
  refine hu.rerun ho (c.slots α e hj) p p' p'' hstep.stopped q' hw hlevel hdist hb ?_
  intro z₀ p₀ y₀ w₀ S₀ h hi hs
  have hρ := hu.radius.pos.le.trans hψ
  have hz₀ : ‖z₀ - signedPath P b hf (c.m.kind e) i.val‖ ≤ ρ := by
    apply (pi_norm_le_iff_of_nonneg hρ).mpr
    intro j
    have hj' := p₀.near.active _ (c.retain_ne_input e i j)
    rw [ActiveSlots.pad_apply,ActiveSlots.pad_apply] at hj'
    exact hj'.trans hψ
  exact (selected_readings (q := (β,E)) ha hc hδ hd hsrc hτ hj
    (by simpa using hρ) hz₀ h hi hs α).2

end Kirchhoff.Unified.Stage.Restore.Clock
