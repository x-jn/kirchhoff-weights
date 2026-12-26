module

public import Damping.SparsePrepare
public import Damping.TransferSample
public import Unified.RestorePassage

@[expose] public section

/-!
# The remote product estimates on every member of a family of arcs

The sample is the one used to certify the physical trial. Its reference
on each long half is identified with the same periodic family, using
the fixed factors chosen before the physical frequencies were rounded.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.Factors Kirchhoff.Cascade.MarkTemplates
open Kirchhoff.Cascade.PassiveRoute
open Kirchhoff.Weights.CutReference Kirchhoff.Weights.Phase
open Kirchhoff.Weights.Old (Reference EdgeBox)
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Passive Kirchhoff.Unified.Stage.Restore
open Damping.Transfer.Modal (Sample Trial markAt)
open Metric

variable {p M K W : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E δ D R A L C T m J Z ε κ Y θ μ τ : ℝ}
    {V : Set Key} {B : Fin 4 → Return} {v : Key → MarkTemplates.Pair} {d : Key → ℝ}
    {n : MovingMarks β E B V v d} {P : CutAssembly.System a f g β E v d}
    {X : Four n P} {b : Values p} {Q : Set (ℝ × ℝ)} {P₀ : Reference Q}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {U sign target width speed : ℕ → ℝ}
    {q : Constants} {e : ℕ → ℕ} {r : HalfStay.Route}
    {I : Type*} {z : I → c.Path} {runs : I → Run}

theorem extra_of_outgoing {S H : ℕ → ℝ} {u : ℕ → ℕ}
    (hp : Allowed S H W u) (he : outgoing S H e = u) : ∀ j, e j ≤ W := by
  intro j
  have h := (hp j).2
  rw [← he] at h
  exact Nat.le_of_add_le_add_left h

/-- The guide, both long comparisons, the near products and the observed
plane in each returned trial all use the very same run. -/
def prepared_family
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
    (hr : Room X δ D) (hQ : Q ⊆ closedBall (β,E) δ)
    (hz : ∀ j, Profile.factors b j ∈ closedBall 1 δ)
    (hbox : ∀ k, EdgeBox X k δ Y)
    (hmatch : ∀ w : Q, ∀ j, markAt n P 0 (Profile.factors b j) false w = P₀.outOrbit j w ∧
      markAt n P 3 (Profile.factors b j) true w = P₀.inOrbit j w)
    (hreg : P₀.Regular Y) (hprep : Prepared r K) (hrate : PreparationRate r μ)
    (hbands : ∀ t, PreparedBands r c.short c.long e K M
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) (runs t)) q.B q.c τ μ)
    (t : I) :
    PreparedTrial q a R (μ/4) μ U c.short c.long e K W M (runTrace c β ω γ (runs t))
      (c.reduced a R β ω (fun i => Real.sqrt β * γ (ω i)) (runs t)) r :=
  let s := (ht t).choose
  let hs := (ht t).choose_spec.2
  prepared_of_trace (h.launch t) (h.stop t) hs hf u hc he (extra_of_outgoing hp he) hb hk
    hA hd hθ hS (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr.positive))
    ((s.native hr hQ hz ω γ (runs t)).long hbox hs.step hmatch) hreg hprep hrate (hbands t)

end Damping.Sparse
