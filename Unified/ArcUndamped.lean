module

public import Unified.ArcMain

@[expose] public section

/-!
# The zero-damping specialization of a finite arc

Here γ vanishes identically and the majorant U is identically one.
The same stopped solution has constant energy, loss zero and the
ordinary determinant-one transfer. There is no additive damping
error in the comparison at the moving mark.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Set
open Damping.Transfer.Modal (weight cost decay relative)

variable {ι : Type*}

theorem zero_decay (a R β : ℝ) (j : ℕ) (ω : ι → ℝ) :
    decay a R β j ω 0 = 0 := by
  funext n
  simp [decay]

theorem unit_rate (R a : ℝ) (j : ℕ) :
    Damping.Waits.err 1 R a j = (Damping.Waits.freq R a j)⁻¹ := by
  simp [Damping.Waits.err]

theorem zero_loss (I : Finset ι) (v : ι → ℝ → ℝ) (s t : ℝ) :
    loss I 0 v s t = 0 := by simp [loss,rate]

theorem zero_transfer (c : ℝ → ℝ) (ρ t : ℝ) : Oop 0 c ρ t = Rop 0 c ρ t := by
  simp [Oop]

variable [DecidableEq ι] {A B : Finset ι}
  {a R β E E' H T m V t₀ t₁ K L Λ d₀ u C ϵ δ r σ τ κ ν t s S S' : ℝ}
  {W F ρ η : ι → ℝ} {P Q x v y w Y U M N : ι → ℝ → ℝ}
  {i l : A} {z b : Modal.Mark.Chart ↥A}

theorem Step.conservation
    (p : Step B A β E E' H T r σ τ u κ ν C W ρ 0 η P Q x v y w Y U i l z t s S)
    {a : ℝ} (ha : a ∈ Icc 0 T) :
    Damping.Arcs.energy (B ∪ A) β x v a = E' ∧ loss (B ∪ A) 0 v 0 a = 0 := by
  have he := (p.stopped.actual.sol.mono (Icc_subset_Icc_right ha.2)).energy_balance ha.1
  rw [p.energy,zero_loss,add_zero] at he
  exact ⟨he,zero_loss ..⟩

theorem Step.undamped_output
    (p : Step B A β E E' H T r σ τ u κ ν C W ρ 0 η P Q x v y w Y U i l z t s S)
    (j : ι) :
    (x j t,v j t) = Rop 0 (curve (B ∪ A) β T x) (ρ j) t (x j 0,v j 0) := by
  simpa using p.single.all_labels p.stopped.actual.toWindow p.support j

theorem Solution.undamped_passive
    (p : Solution B A β E E' H T m ν u C r σ τ κ d₀ W F ρ 0 η P Q
      x v y w Y U M N i l z b t s S S')
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ j, j ≠ i → ‖z j - b j‖ ≤ D) (ξ : ℝ) :
    ‖Rop 0 (curve (B ∪ A) β T x) ξ t -
      Rop 0 (curve A (entryParameter B β E' P Q).1 T M) ξ S'‖ ≤ C * |ξ| * (D+r) := by
  have hb := p.step.stopped.actual.beta.le
  simpa using p.passive D hD hd 0 (by simp) (by simpa using hb) ξ

variable {𝒮 ℋ : ℕ → ℝ} {gen : ι → ℕ} {ω : ι → ℝ} {j : ℕ}
  {J : ℝ × ℝ → Modal.Mark.Chart ↥A} {D : ℝ × ℝ → ℝ}
  {X Z : ℝ × ℝ → ι → ℝ → ℝ}

theorem Ready.undamped (h : Ready a R β E H T m V t₀ t₁ K L d₀ u C ϵ δ 1 𝒮 ℋ)
    (p : Data B A a R β E E' H Λ L δ 1 𝒮 ℋ gen ω η 0 j P Q i z (J (β,E)))
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D X Z) :
    let q := entryParameter B β E' P Q
    ∃ x v y w Y U t s S,
      Solution B A β E E' H T (m/2) (V/3) u C (Damping.Waits.freq R a j)⁻¹ σ
        (D (β,E)) κ d₀ (weight a R gen A) (cost a R gen A) (relative a R j ω)
        0 η P Q x v y w Y U (X q) (Z q) i l z (J q) t s S (D q) := by
  simpa only [zero_decay,unit_rate] using h.solve p o

end Kirchhoff.Unified.Arc
