module

public import Kirchhoff.Cascade.HalfStay

@[expose] public section

/-!
# Planar normal forms for moving return matrices

We allow the true determinant-one matrices in a band to move in a small
neighbourhood of a fixed nonresonant nominal return. The hyperbolic
multiplier is signed. Its absolute value is the divisor for travel in
either direction. Both normal forms are expressed in physical coordinates.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MovingSpectrum

open Cascade Cascade.Directions

/-- Expanding real root with its sign, or one on the elliptic region. -/
def root (W : Op) : ℝ :=
  let t := Elliptic.tr W
  if 2 < t then (t + Real.sqrt (t^2 - 4)) / 2
  else if t < -2 then (t - Real.sqrt (t^2 - 4)) / 2
  else 1

def proj (W : Op) : Op := Products.expanding W (root W)

def split (W : Op) (t : ℝ) : Op := proj W + t • (1 - proj W)

/-- One elliptic neighbourhood, with the same Lipschitz estimate for
an arbitrary accumulated angle. -/
structure EllipticBox (U : Op) (δ C : ℝ) : Prop where
  radius : 0 < δ
  one : 1 ≤ C
  spec : ∀ {W : Op}, ‖W - U‖ ≤ δ → |Elliptic.tr W| < 2
  divisor : ∀ {W : Op}, ‖W - U‖ ≤ δ → root W = 1
  step : ∀ {W : Op}, ‖W - U‖ ≤ δ → W.det = 1 →
    Elliptic.turn (Elliptic.J W) (Elliptic.angle W) = W
  mul : ∀ {W : Op}, ‖W - U‖ ≤ δ → W.det = 1 → ∀ t s : ℝ,
    Elliptic.turn (Elliptic.J W) t * Elliptic.turn (Elliptic.J W) s =
      Elliptic.turn (Elliptic.J W) (t+s)
  bound : ∀ {W : Op}, ‖W - U‖ ≤ δ → ∀ t : ℝ, ‖Elliptic.turn (Elliptic.J W) t‖ ≤ C
  lip : ∀ {W V : Op}, ‖W - U‖ ≤ δ → ‖V - U‖ ≤ δ → ∀ t : ℝ,
    ‖Elliptic.turn (Elliptic.J W) t - Elliptic.turn (Elliptic.J V) t‖ ≤ C * ‖W - V‖
  angle : ∀ {W V : Op}, ‖W - U‖ ≤ δ → ‖V - U‖ ≤ δ →
    |Elliptic.angle W - Elliptic.angle V| ≤ C * ‖W - V‖

/-- One hyperbolic neighbourhood, with a uniform contraction factor. -/
structure HyperbolicBox (U : Op) (δ C q : ℝ) : Prop where
  radius : 0 < δ
  one : 1 ≤ C
  nonneg : 0 ≤ q
  lt : q < 1
  spec : ∀ {W : Op}, ‖W - U‖ ≤ δ → 2 < |Elliptic.tr W|
  large : ∀ {W : Op}, ‖W - U‖ ≤ δ → 1 < |root W|
  factor : ∀ {W : Op}, ‖W - U‖ ≤ δ → (root W)⁻¹ ^ 2 ≤ q
  step : ∀ {W : Op}, ‖W - U‖ ≤ δ → W.det = 1 →
    split W ((root W)⁻¹ ^ 2) = (root W)⁻¹ • W
  mul : ∀ {W : Op}, ‖W - U‖ ≤ δ → W.det = 1 → ∀ t s : ℝ,
    split W t * split W s = split W (t*s)
  bound : ∀ {W : Op}, ‖W - U‖ ≤ δ → ∀ t ∈ Set.Icc (0:ℝ) 1, ‖split W t‖ ≤ C
  lip : ∀ {W V : Op}, ‖W - U‖ ≤ δ → ‖V - U‖ ≤ δ → ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖split W t - split V t‖ ≤ C * ‖W - V‖
  divisor : ∀ {W V : Op}, ‖W - U‖ ≤ δ → ‖V - U‖ ≤ δ →
    |root W - root V| ≤ C * ‖W - V‖

@[simp] theorem split_one (W : Op) : split W 1 = 1 := by
  simp [split]

@[simp] theorem split_zero (W : Op) : split W 0 = proj W := by
  ext x i; simp [split]

theorem continuous_split (W : Op) : Continuous (split W) :=
  continuous_const.add (continuous_id.smul continuous_const)

end Kirchhoff.Gevrey.MovingSpectrum
