module

public import Unified.RestoreEntries
public import Unified.InverseIdealClock
public import Unified.TrialBudget

@[expose] public section

/-!
# Launching a signed physical extension

Each event center is a genuine cut time. The common positive lower
bound on the left endpoint of the event window is independent of
the length of the extension. This is the same bound used to convert
arc estimates to pointwise estimates per unit of elapsed time.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors Cascade.MarkTemplates
open Cascade.UniformInverse Weights.Inverse Weights.Old
open Damping.Waits Damping.Sparse
open Damping.Arcs (Radius)
open Damping.Transfer.Modal (relative)
open Bootstrap (Parameters Reference pureWeight evaluate Regular)

variable {p M : ℕ} [NeZero p] {a f g β E δ D μ H ξ T d ν : ℝ} {A₀ : Fin 4 → Return}
    {y : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y T₀}
    {b : Values p} {hb : ∀ r, (P r).b.frame = CutFrame.frame r} {τ : ℕ → ℝ}

theorem Centers.lower {c : Clock Bool p M} (h : c.Centers P b hb τ)
    (hc : CutAssembly.selectedFamily P A₀ δ D μ b hb) (hδ : 0 < δ) (hd : d ≤ δ)
    (s : ℕ) (hs : s < c.N) : δ ≤ τ s - d := by
  obtain ⟨e,i,j,rfl,hj⟩ := c.locate hs
  rw [h e i j hj]
  exact (transverse_cut (hc.windows (c.m.kind e)) hδ i.val).left.trans
    (sub_le_sub_left hd _)

variable {K : ℕ} {c : Clock Bool p (M+1)}
    {R α ψ J D₀ G L A L₀ : ℝ} {U : ℕ → ℝ}
    {B : c.Box} {X : Parameters c.m (Forecast.State Label)}
    {P₀ : Reference c.m S (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    {ω : Label → ℝ} {γ : ℝ → ℝ}

theorem selected_open
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P A₀ δ D μ b hb)
    (hg : ∀ k : EdgeTypes.K p Bool, Ideal.Bounds (base β E a f g b k) H ξ)
    (hw : Ideal.Aperture D H T δ d ν ξ)
    (hf : FrequencyBox a R β A L₀ H ω γ U c.short c.long)
    (hrel : ∀ n l, l ∈ activeAt n →
      |relative a R (n/4) ω l - localFreq a f g b n l| ≤ err U R a (n/4))
    (hE : 0 ≤ E) (hrad : Radius β E δ H T d ν ψ)
    (ho : Opening a R α ψ J D₀ G U c.short c.long)
    (hr : Ready a R α U c.short c.long K)
    (hJ : 0 ≤ J) (hD : 0 ≤ D₀) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hanchor : B.Anchored) (hα : B.α = α) (hj : B.radius = J)
    (hweight : ∀ e (i : c.Time e), B.w e i.val =
      weight a R α U c.short c.long c.out K M (c.stamp e i))
    (hcost : ∀ n, B.energyRad n ≤ G * weight a R α U c.short c.long c.out K M n.val)
    (hcap : ∀ v t, B.rad v t = cutoff α c.short (c.slotLabel v).1)
    (hread : Models (c := c) B X α K)
    (hmodel : NodeBound c.m I α (pureWeight c.m a R U c.short c.long c.out)
      (B.Y₀ - evaluate P₀ (forecast (c := c) β X)) D₀)
    (hreg : Regular P₀ I α L Q) (hQ : (β,E) ∈ Q)
    (hq : ∀ e i, forecast (c := c) β X e i ∈ Q)
    (hd : ∀ e i, dist (forecast (c := c) β X e i) (β,E) ≤ openingGap ψ L)
    (hn : ∀ e i, P₀ e i (β,E) = signedPath P b hb (c.m.kind e) i.val) :
    ∃ (τ : ℕ → ℝ) (Y : B.box → Run), c.Centers P b hb τ ∧
      c.Paired a R β H E ω (dragOf β ω γ) (localFreq a f g b) U 1 (fun _ => T) τ
        (fun _ => d) (fun _ => ν) (fun t : B.box => t.val) Y ∧
      c.BoxInputs a R α β E δ H T d ν δ ψ ω (dragOf β ω γ) (localFreq a f g b) U 1 τ B
        (fun e i => signedPath P b hb (c.m.kind e) i.val) ∧
      (∀ t : B.box, ∀ s ≤ c.N, 0 < c.margin β t.val s) ∧
      (∀ n, B.E₀ n + B.energyRad n ≤ H) ∧
      ∀ t : B.box, ∀ s ≤ c.N, δ^2/2 ≤ c.margin β t.val s := by
  obtain ⟨τ,hτ,h⟩ := c.selected_nominal ha hc hg hw
  have hi := h.box_inputs hf hrel (fun _ _ => abs_one)
    (hτ.lower hc hw.margin hw.radius) hrad ho hr hJ hD hG hL
    hanchor hα hj hweight hcost hcap hread hmodel hreg hQ hq hd hn
  obtain ⟨Y,hY,hp⟩ := h.open_trials (c.selected_margin hc hw.margin) hf hrel
    (fun _ _ => abs_one) hE hw.margin hrad ho hr hJ hD hG hL
    hanchor hα hj hweight hcost hcap hread hmodel hreg hQ hq hd hn
  exact ⟨τ,Y,hτ,hY,hi,hp⟩

end Kirchhoff.Unified.Stage.Restore.Clock


/-!
# Uniform opening scale after the trial constants have been fixed

The parameter neighborhood is chosen after the uniform comparison
radius and before the wait family. The same scale then applies to
every finite extension in that family.
-/

namespace Kirchhoff.Unified.Stage

open Restore Filter
open scoped Topology

structure LaunchScale (a R μ L ψ ν D H J : ℝ) (U S H₁ : ℕ → ℝ) : Prop where
  gap : ν/2 ≤ openingGap ψ L
  opening : Opening a R (μ/4) ψ J D (energyCap a H μ) U S H₁

variable {a μ L ψ ν : ℝ}

theorem launch_scales (hμ : 0 < μ) (hψ : 0 < ψ) (hL : 0 ≤ L) (a : ℝ) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ (D H J : ℝ),
      ∀ {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}, Family a 𝒰 𝒮 ℋ →
        ∀ᶠ R : ℝ in atTop, LaunchScale a R μ L ψ ν D H J (𝒰 R) (𝒮 R) (ℋ R) := by
  have hgap := openingGap_pos hψ hL
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hgap).filter_mono nhdsWithin_le_nhds] with ν hν h₁
  intro D H J 𝒰 𝒮 ℋ hw
  filter_upwards [opening_eventually hw (show 0 < μ/4 by positivity) hψ J D
    (energyCap a H μ)] with R ho
  exact ⟨(half_le_self (le_of_lt hν)).trans h₁.le,ho⟩

end Kirchhoff.Unified.Stage
