module

public import Damping.SparsePassage
public import Unified.BootstrapClock

@[expose] public section

/-!
# Frequency and damping data for the physical bootstrap

The same pointwise cap used to place each packet and to estimate
the transfer products supplies the damping estimates on every
support, uniformly in the stage.
-/

noncomputable section
namespace Damping.Sparse

open Kirchhoff.Cascade Kirchhoff.Cascade.EdgeTypes
open Kirchhoff.Cascade.Trial.Active (Periods)
open Kirchhoff.Weights.Inverse
open Kirchhoff.Unified.Stage Kirchhoff.Unified.Stage.Restore
open Damping.Waits

variable {a R β A L C : ℝ} {ω : Label → ℝ} {γ : ℝ → ℝ}
    {U S₀ H₀ : ℕ → ℝ}

theorem FrequencyBox.spectra (hf : FrequencyBox a R β A L C ω γ U S₀ H₀) (M : ℕ) :
    (∀ i ∈ support M, 0 < ω i) ∧
    (∀ i ∈ support M, |ω i| ≤ A * freq R a i.1) ∧
    (∀ i ∈ support M, 0 ≤ Real.sqrt β * γ (ω i) ∧
      Real.sqrt β * γ (ω i) ≤ |ω i| ∧ Real.sqrt β * γ (ω i) ≤ U i.1) := by
  have hb := hf.boxes M 0
  refine ⟨hb.pos,fun i hi => (abs_of_pos (hb.pos i hi)).trans_le (hb.hi i hi),?_⟩
  intro i hi
  obtain ⟨h,h'⟩ := hf.drag hi
  have hg := hb.drag i hi _ (hb.hi i hi)
  exact ⟨h,h',(mul_le_of_le_one_left (hb.sign i hi) (Real.sqrt_le_one.mpr hb.upper)).trans
    ((le_add_of_nonneg_left zero_le_one).trans hg)⟩

variable {σ : Type} {p M : ℕ} [NeZero p] {c : Clock σ p M}
    {α T : ℝ} {sign τ w m : ℕ → ℝ} {box : c.Box} {Y : box.box → Run}
    {P Q : Periods (S (p := p) (σ := σ))} {t : box.box}
    {X : box.box → c.State} {F : box.box → Bands c.m S}

theorem dynamics_of_passage
    (hp : c.Passage a R β ω (fun i => Real.sqrt β * γ (ω i)) sign (fun _ => T)
      τ w m (fun u : box.box => u.val) Y)
    (hf : FrequencyBox a R β A L C ω γ U c.short c.long)
    (hs : box.Solves P Q (fun u => c.activeOut (Y u)) X F
      (fun u => c.transfer a R β ω (fun i => Real.sqrt β * γ (ω i)) (Y u))
      (fun u => c.exponentAt a R (fun i => Real.sqrt β * γ (ω i)) (Y u))
      (fun u => c.cost a R (fun i => Real.sqrt β * γ (ω i)) (Y u)) t)
    (hrad : ∀ b : c.Slot, ∀ u : b.Local c.N,
      box.rad b u = cutoff α c.short (c.slotLabel b).1)
    (hsign : |sign 0| = 1) (hm : 0 ≤ c.margin β t.val 0) :
    Bootstrap.Dynamics c a R α β box.E A T U ω
      (fun i => Real.sqrt β * γ (ω i)) sign t.val (Y t) := by
  obtain ⟨hpos,hfreq,hdrag⟩ := hf.spectra M
  refine ⟨Clock.equations_of_solves (A := Y) hs,hp.launch t,hp.stop t,c.small_box t hrad,
    hpos,hsign,hm,t.property.2.2.2.2,?_,hfreq,hdrag⟩
  exact fun s hs' => (hp.hit t s hs').mem.2

end Damping.Sparse
