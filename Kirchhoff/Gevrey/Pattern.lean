module

public import Kirchhoff.Cascade.FarFamily
public import Kirchhoff.Gevrey.Scale

@[expose] public section

/-!
# Fixed parameters for the logarithmic spectral weight

The coarse box is fixed before choosing the band width. The pattern
adds the admissible periodic array and all four signed edge families.
There is no choice of waits or of a truncation in this structure.
-/

noncomputable section
namespace Kirchhoff.Gevrey

open Cascade Cascade.Factors Cascade.EdgeTypes Cascade.EdgeSampling
open Filter Set

structure Box where
  β : ℝ
  E : ℝ
  a : ℝ
  f : ℝ
  g : ℝ
  L : ℝ
  U : ℝ
  d : ℝ
  D : ℝ
  μ : ℝ
  shift : Shift
  hβ : β ∈ Ioc 0 (1/2)
  hE : E ∈ Ioc 0 1
  ha : 1 < a
  hf : 0 < f
  hfg : f < g
  hL : 0 < L
  hU : 0 < U
  hd : 0 < d
  hD : 0 < D
  hμ : 0 < μ
  hshift : 0 < shift.x
  hratio : 1 < Scale.ratio a shift

namespace Box
variable (B : Box)

def α : ℝ := B.μ / 8
def r : ℝ := B.α / (8 * B.a)
def ξ : ℝ := B.r / 4
abbrev H (J : ℕ) := Scale.H B.a B.shift J
abbrev base (J : ℕ) := Scale.base B.a B.shift J
abbrev rad (J : ℕ) := Scale.rad B.a B.shift B.r J
abbrev tol (J : ℕ) := Scale.tol B.a J

theorem ha₀ : 0 < B.a := zero_lt_one.trans B.ha
theorem hα : 0 < B.α := div_pos B.hμ (by norm_num)
theorem hαμ : B.α < B.μ := by unfold α; linarith [B.hμ]
theorem hr : 0 < B.r := div_pos B.hα (mul_pos (by norm_num) B.ha₀)
theorem hξ : 0 < B.ξ := div_pos B.hr (by norm_num)
theorem hξr : 3 * B.ξ < B.r := by unfold ξ; linarith [B.hr]

end Box

structure Pattern (B : Box) (K : ℕ) where
  pos : 0 < K
  p : ℕ
  [period : NeZero p]
  b : Values p
  tag : ℕ → Bool
  cuts : Cuts p Bool
  x : Points p Bool
  z : Marks p Bool
  z' : Marks p Bool
  ν : EdgeTypes.K p Bool → ℝ
  C₀ : EdgeTypes.K p Bool → ℝ
  H₀ : EdgeTypes.K p Bool → ℝ
  A : ℕ → PassiveRoute.Piece
  P : Trial.Active.Periods (EdgeTypes.S (p := p) (σ := Bool))
  Q : Trial.Active.Periods (EdgeTypes.S (p := p) (σ := Bool))
  family : EdgeSampling.Family B.β B.E B.a B.f B.g B.D B.d B.d B.d B.d B.μ
    b tag cuts x z z' ν C₀ H₀ A P Q
  prepared : PassiveRoute.Prepared (PassiveRoute.route B.a B.f B.g b A) K
  bounds : ∀ i : Label, B.L * B.a^i.1 ≤ Ω B.a B.f B.g b i ∧
    Ω B.a B.f B.g b i ≤ B.U * B.a^i.1
  separation : ∃ η : ℝ, 0 < η ∧ ∀ i j : Label, i ≠ j →
    η * max (Ω B.a B.f B.g b i) (Ω B.a B.f B.g b j) ≤
      |Ω B.a B.f B.g b i - Ω B.a B.f B.g b j|

attribute [instance] Pattern.period

namespace Pattern
variable {B : Box} {K : ℕ} (p : Pattern B K)

abbrev route := PassiveRoute.route B.a B.f B.g p.b p.A
abbrev freq := Ω B.a B.f B.g p.b
abbrev familyMap := EdgeSampling.maps B.β B.E B.a B.f B.g p.b p.cuts
abbrev jac := EdgeSampling.derivatives B.β B.E B.a B.f B.g p.b p.cuts p.x

def data (J R N : ℕ) (w : ℕ → ℕ) : Trial.Data N w Gluing.Pair :=
  Trial.Reference.data I (kind_card p.p p.tag) (fun k i => p.x k i)
    (Trial.Reference.shared I p.z p.z' (kind (N := N) p.p p.tag)) w
    (fun _ => Scale.eps J) B.α (B.rad J)
    (Far.slowBound B.β B.E B.a B.U B.D) (Frequencies.ρ R p.freq B.a)

end Pattern
end Kirchhoff.Gevrey
