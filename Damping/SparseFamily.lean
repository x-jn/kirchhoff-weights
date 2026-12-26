module

public import Damping.SparseReference
public import Damping.SparseSamples
public import Damping.SparseShot

@[expose] public section

/-!
# Prepared trials and physical readings over the whole trial box

Both endpoints use the incident periods of the selected family. The
same constants bound the durations and the band errors at every
point, before the fixed point is chosen.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes Kirchhoff.Cascade.Factors
open Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Coupled Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Old (Reference)
open Kirchhoff.Weights.Inverse (BandsClose FixedEnds)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Sample Trial)

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p (M+1)}
    {a f g β E δ D R A L C T m J Z ε κ Y θ μ τ η : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d : Key → ℝ}
    {n : MovingMarks β E B V v d} {P : CutAssembly.System a f g β E v d}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)} {P₀ : Reference Q}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U sign target width speed : ℕ → ℝ}
    {q : Constants} {e : ℕ → ℕ} {lo hi : ℝ}
    {frame : ∀ j, (P j).b.frame = CutFrame.frame j}
    {ι : Type*} {z : ι → c.Path} {runs : ι → Run}

theorem readings_of_family
    (hguide : Guidance X b P₀ δ D Y μ K)
    (hsel : CutAssembly.selectedFamily P B lo hi μ b frame) (htag : c.tag = tags (signs P))
    (h : c.Passage a R β ω (fun i => Real.sqrt β * γ (ω i)) sign
      (fun _ => T) target width speed z runs)
    (ht : ∀ t, ∃ s : Sample c X b Q, s.z = z t ∧
      Trial (runTrace c β ω γ (runs t)) (s.model δ) a R A L C T m J Z ε κ
        U c.short c.long c.out c.N)
    (hf : FrequencyBox a R β A L C ω γ U c.short c.long)
    (u : Uniform q a R (μ/4) μ U c.short c.long K W)
    (hc : Transfer.Constants C T m J Y Z)
    (hp : Allowed c.short c.long W c.out) (he : outgoing c.short c.long e = c.out)
    (hb : Transfer.Budget a R (μ/4) (max A L) C T m J Y Z (Real.exp (-δ)) κ
      U c.short c.long W)
    (hk : Transfer.Width a L⁻¹ (max A L) Z (Real.exp (-δ)) θ (μ/4) K)
    (hA : Transfer.pastConst (2*Z) a L⁻¹ ≤ q.A) (hd : T ≤ q.d)
    (hθ : θ < 1) (hS : ∀ j, c.short (j+1) ≤ a^θ * c.short j)
    (hbands : ∀ t, PreparedBands (itinerary P b) c.short c.long e K (M+1)
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) (runs t)) q.B q.c τ μ)
    (hτ : τ ∈ Set.Icc (0 : ℝ) η) :
    let r := itinerary P b
    let F := periodTable β E a f g b v B false
    let G := periodTable β E a f g b v B true
    let Δ := fun i => Real.sqrt β * γ (ω i)
    ∃ w : ∀ t, PreparedTrial q a R (μ/4) μ U c.short c.long e K W (M+1)
        (runTrace c β ω γ (runs t)) (c.reduced a R β ω Δ (runs t)) r,
      ∀ t,
        let Aₜ := c.bandsAt a R β ω Δ e K (runs t)
        (w t).M = Z ∧ (w t).T = T ∧ (w t).t = τ ∧ (w t).B = max A L ∧
        c.TrackedPast q a R (μ/4) μ U K W r F G Aₜ (c.transfer a R β ω Δ (runs t))
          (c.exponentAt a R Δ (runs t)) ∧
        (∀ j < c.N, (runs t).D j ∈ Set.Icc Z⁻¹ T) ∧
        BandsClose c.m F G Aₜ η ∧ FixedEnds c.m I Aₜ ∧
        ∀ l : c.Slot, c.Reading e K (c.reduced a R β ω Δ (runs t)) r l
          (l.product Aₜ) (l.vector F G) := by
  intro r F G Δ
  let w := prepared_family h ht hf u hc hp he hb hk hA hd hθ hS
    hguide.room hguide.inside hguide.factors hguide.edges hguide.ends hguide.regular
    hguide.route hguide.rate hbands
  exact ⟨w,fun t => ⟨rfl,rfl,rfl,rfl,readings_of_selection hsel htag (w t) he hτ.1 hτ.2⟩⟩

end Damping.Sparse
