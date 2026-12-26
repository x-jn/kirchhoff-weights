module

public import Damping.SpectralNarrow
public import Damping.SpectralPhysical
public import Damping.SpectralMomentPaths

@[expose] public section

/-!
# Evolution of the genuine spectral reconstruction

Each response is a continuous pair on the two-parameter ball. Only
values on the graph of the physical damping enter the solution. The
coefficient uses the full sum of the actual probability moments, and
the operator and time derivatives use the frequency at each point.
-/

noncomputable section
namespace Damping.Clusters.Narrow
open MeasureTheory Set Kirchhoff.Weights Kirchhoff.Weights.Cluster

variable {ι Y H : Type*} [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : H ≃ₗᵢ[ℝ] Lp ℝ 2 ν} {ω : Y → ℝ} {γ : ℝ → ℝ} {c r d : ι → ℝ}
  {β : ℝ} (F : Narrow ι U ω γ c r) (hβ : β ≤ 1)
  (hd : ∀ i, d i ∈ phaseWindow γ (c i) (r i))

abbrev Balls (β : ℝ) (γ : ℝ → ℝ) (d r : ι → ℝ) (i : ι) :=
  Band (spectralParam β γ (d i)) (r i)

def X (z : ι → Pair) (h : Curves (Balls β γ d r)) : F.windows.Profile :=
  F.windows.position (F.curve hβ hd) z h

def V (z : ι → Pair) (h : Curves (Balls β γ d r)) : F.windows.Profile :=
  F.windows.velocity (F.curve hβ hd) z h

def strainSum (z : ι → Pair) (h : Curves (Balls β γ d r)) : ℝ :=
  ∑' i, moment (F.windows.law (F.curve hβ hd) i) (z i).1 (first (h i))

def kineticSum (z : ι → Pair) (h : Curves (Balls β γ d r)) : ℝ :=
  ∑' i, moment (F.windows.law (F.curve hβ hd) i) (z i).2 (second (h i))

variable {J : Set ℝ} {z : ℝ → ι → Pair} {h : ℝ → Curves (Balls β γ d r)}

/-- Equations are required only along the physical parameter curve.
The time derivative includes the derivative of the central trajectory. -/
def Motion (J : Set ℝ) (z : ℝ → ι → Pair) (h : ℝ → Curves (Balls β γ d r)) : Prop :=
  ∀ i, ∀ x : ↥(F.windows.cell i), ∀ t ∈ J,
    let p := F.curve hβ hd i x
    let Z := z t i + h t i p
    let C := β + F.strainSum hβ hd (z t) (h t)
    HasDerivWithinAt (fun s => z s i + h s i p)
      (p.val.1 * Z.2, -p.val.1 * C * Z.1 - p.val.2 * Z.2) J t

theorem pair_motion (hm : F.Motion hβ hd J z h) :
    F.windows.PairMotion J (fun x => Real.sqrt β * γ x)
      (fun t => β + F.strainSum hβ hd (z t) (h t))
      (fun t => F.X hβ hd (z t) (h t)) (fun t => F.V hβ hd (z t) (h t)) := by
  intro i x t ht
  change HasDerivWithinAt (fun s => z s i + h s i (F.curve hβ hd i x))
    (x.val * (z t i + h t i (F.curve hβ hd i x)).2,
     -x.val * (β + F.strainSum hβ hd (z t) (h t)) *
       (z t i + h t i (F.curve hβ hd i x)).1 -
     2 * (Real.sqrt β * γ x.val) * (z t i + h t i (F.curve hβ hd i x)).2) J t
  rw [← mul_assoc (2 : ℝ) (Real.sqrt β) (γ x.val)]
  exact hm i x t ht

variable [CompleteSpace H]

theorem strain_eq (hr : F.windows.Controlled J z h) {t : ℝ} (ht : t ∈ J) :
    F.strainSum hβ hd (z t) (h t) = ‖F.windows.total (F.X hβ hd (z t) (h t))‖^2 :=
  (hr.position_moments (F.curve hβ hd) ht).tsum_eq

theorem kinetic_eq (hr : F.windows.Controlled J z h) {t : ℝ} (ht : t ∈ J) :
    F.kineticSum hβ hd (z t) (h t) = ‖F.windows.total (F.V hβ hd (z t) (h t))‖^2 :=
  (hr.velocity_moments (F.curve hβ hd) ht).tsum_eq

def displacement (z : ι → Pair) (h : Curves (Balls β γ d r)) : F.windows.Profile :=
  F.windows.unweight (F.X hβ hd z h)

omit [CompleteSpace H] in
theorem displacement_rapid (hr : F.windows.Controlled J z h) :
    F.windows.Rapid J (fun t => F.displacement hβ hd (z t) (h t)) :=
  (hr.position_rapid (F.curve hβ hd)).unweight

omit [CompleteSpace H] in
theorem velocity_rapid (hr : F.windows.Controlled J z h) :
    F.windows.Rapid J (fun t => F.V hβ hd (z t) (h t)) :=
  hr.velocity_rapid (F.curve hβ hd)

theorem solves (hr : F.windows.Controlled J z h) (hm : F.Motion hβ hd J z h) :
    F.windows.Solves J (fun x => Real.sqrt β * γ x)
      (fun t => β + ‖F.windows.powerTotal (1/2) (F.displacement hβ hd (z t) (h t))‖^2)
      (fun t => F.displacement hβ hd (z t) (h t)) (fun t => F.V hβ hd (z t) (h t)) :=
  (F.pair_motion hβ hd hm).kirchhoff (m := fun x => β + x)
    fun _ ht => congrArg (β + ·) (F.strain_eq hβ hd hr ht)

variable [Countable ι]

theorem physical_strain (hr : F.windows.Controlled J z h) {t : ℝ} (ht : t ∈ J) :
    Local.strain ν ω (F.windows.coord (F.displacement hβ hd (z t) (h t))) =
      F.strainSum hβ hd (z t) (h t) :=
  ((hr.position_rapid (F.curve hβ hd)).strain_unweight ht).trans
    (F.strain_eq hβ hd hr ht).symm

/-- The unnormalized equation with linear Kirchhoff law β + s.
All powers of the lifted displacement and velocity have continuous
graphs by displacement_rapid and velocity_rapid. -/
theorem evolution (h0 : 0 ∈ J) (hJ : J.OrdConnected) (hw : ∀ y, 0 ≤ ω y)
    (hr : F.windows.Controlled J z h) (hm : F.Motion hβ hd J z h) :
    Spectral.Evolution U ω (fun y => Real.sqrt β * γ (ω y)) (fun s => β + s) J
      (F.windows.total (F.displacement hβ hd (z 0) (h 0)))
      (F.windows.total (F.V hβ hd (z 0) (h 0)))
      (fun t => F.windows.total (F.displacement hβ hd (z t) (h t)))
      (fun t => F.windows.total (F.V hβ hd (z t) (h t))) :=
  (F.solves hβ hd hr hm).evolution (m := fun s => β + s) h0 hJ hw
    (F.displacement_rapid hβ hd hr) (F.velocity_rapid hβ hd hr) (fun _ _ => rfl)

end Damping.Clusters.Narrow
