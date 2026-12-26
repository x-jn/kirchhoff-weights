module

public import Weights.PhaseSample
public import Weights.PhaseRoute

@[expose] public section

/-!
# Raw half-stay estimates

The signed comparison for hyperbolic returns is obtained by freezing
the attached flight at its nominal value, then cancelling it. The
actual flight is retained in the bounds and in the scalar tests.
-/

noncomputable section

namespace Kirchhoff.Weights.Phase

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute Cascade.BandLimit
open Gevrey.MovingProduct Filter Finset
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {r : HalfStay.Route} {K : ℕ}
    {i : ι → Label} {j s n : ι → ℕ} {U : ι → ℕ → Op}
    {ε μ : ℝ} {d : HalfStay.Data} {a : ι → Half}

def signedReturns (d : HalfStay.Data) (a : Half) :=
  if d.out then backwards (a.factors d) 0 a.count else segment (a.factors d) 0 a.count

def nominal (d : HalfStay.Data) (a : Half) : Half :=
  ⟨a.count,a.A,d.flight⟩

def Partial (d : HalfStay.Data) (a : Half) (A : ℝ) : Prop :=
  (d.out → ‖a.flight‖ ≤ A) ∧
  ∀ b k, b+k ≤ a.count → ‖segment (a.factors d) b k‖ ≤ A

def Raw (d : HalfStay.Data) (a : Half) (A ε μ : ℝ) : Prop :=
  Partial d a A ∧
  (¬d.hyper → ∀ k, a.b d k = 1) ∧
  (d.hyper → ∀ k, |a.b d k + (a.b d k)⁻¹ - Elliptic.tr d.U| ≤ μ) ∧
  (d.hyper → ‖signedReturns d a - rank (returnVector d) d.limit.w‖ ≤ ε)

theorem rank_left (P : Op) (v : Plane) (w : Row) :
    P * rank v w = rank (P v) w := by
  apply ContinuousLinearMap.ext
  intro x
  exact map_smul P (w x) v

theorem nominal_family (h : Family l d a) : Family l d (fun x => nominal d (a x)) :=
  ⟨h.valid,h.count,h.det,h.close,fun _ => tendsto_const_nhds,h.tv⟩

theorem return_limit (h : Family l d a) (hh : d.hyper) :
    Tendsto (fun x => signedReturns d (a x) - rank (returnVector d) d.limit.w) l (𝓝 0) := by
  by_cases ho : d.out
  · have ht := (nominal_family h).limit.const_mul (adjugate d.flight)
    rw [mul_zero] at ht
    apply ht.congr'
    refine Eventually.of_forall fun x => ?_
    simp only [Half.signed,nominal,model,ite_eq_left ho,ite_eq_left hh,
      signedReturns,returnVector,mul_sub,← mul_assoc,adjugate_mul h.valid.central,one_mul,
      rank_left]
    rfl
  · apply h.limit.congr'
    refine Eventually.of_forall fun x => ?_
    simp only [Half.signed,model,ite_eq_right ho,ite_eq_left hh,signedReturns,returnVector]

theorem return_trace (h : Family l d a) (hh : d.hyper) (hμ : 0 < μ) :
    ∀ᶠ x in l, ∀ k, |(a x).b d k + ((a x).b d k)⁻¹ - Elliptic.tr d.U| ≤ μ := by
  have h₀ : 2 < |Elliptic.tr d.target| := by rw [h.valid.target_trace]; exact hh
  obtain ⟨δ,C,q,hb⟩ := Gevrey.MovingSpectrum.hyperbolic_box h₀
  obtain ⟨ρ,hρ,ht⟩ := Metric.continuousAt_iff.mp
    (Gevrey.MovingSpectrum.contDiff_tr.continuous.continuousAt (x := d.target)) μ hμ
  filter_upwards [h.closeW hb.radius,h.closeW (half_pos hρ)] with x hx hy k
  have hk := (Gevrey.MovingSpectrum.root_hyp (hb.spec (hx k))).2
  rw [Half.b,hk,← h.valid.target_trace,← Real.dist_eq]
  apply le_of_lt
  exact ht (by rw [dist_eq_norm]; exact (hy k).trans_lt (half_lt_self hρ))

theorem partial_family (h : Family l d a) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ x in l, Partial d (a x) A := by
  obtain ⟨B,_,hb⟩ := h.interior_bounded
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop ‖d.flight‖] with A hA hA'
  by_cases ho : d.out
  · filter_upwards [hb,(h.flight ho).norm.eventually (ge_mem_nhds hA')] with x hx hf
    exact ⟨fun _ => hf,fun b k hk => (hx b k hk).trans hA⟩
  filter_upwards [hb] with x hx
  exact ⟨fun h' => (ho h').elim,fun b k hk => (hx b k hk).trans hA⟩

/-- A single subproduct bound precedes the choice of matrix and trace
accuracy. The family is allowed to range over every prepared path. -/
theorem Samples.raw (h : Samples l r K i j s n U) (hr : Prepared r K) :
    ∀ᶠ A : ℝ in atTop, ∀ ε μ : ℝ, 0 < ε → 0 < μ →
      ∀ᶠ x in l,
        let d := r.data (i x) (j x)
        Raw d (sample d (U x) (s x) (n x)) A ε μ := by
  have hp : ∀ᶠ A : ℝ in atTop, ∀ d ∈ r.recorded K,
      ∀ᶠ x in Samples.atData l r i j d, Partial d
        (sample (r.data (i x) (j x)) (U x) (s x) (n x)) A :=
    (eventually_all_finite hr.finite).mpr fun _ hd => partial_family (h.family hr hd)
  filter_upwards [hp] with A hA ε μ hε hμ
  apply h.assemble hr
  intro d hd
  have hf := h.family hr hd
  by_cases hh : d.hyper
  · filter_upwards [Samples.same l r i j d,hA d hd,return_trace hf hh hμ,
      (return_limit hf hh).norm.eventually (ge_mem_nhds
        (show ‖(0 : Op)‖ < ε by simpa using hε))] with x hx h₁ h₂ h₃
    rw [← hx] at h₁ h₂ h₃ hh
    exact ⟨h₁,fun hn => (hn hh).elim,fun _ => h₂,fun _ => h₃⟩
  · filter_upwards [Samples.same l r i j d,hA d hd,
      (h.elliptic hr).filter_mono (show Samples.atData l r i j d ≤ l from inf_le_left)]
      with x hx h₁ h₂
    rw [← hx] at h₁ hh
    exact ⟨h₁,h₂,fun hh' => (hh hh').elim,fun hh' => (hh hh').elim⟩

end Kirchhoff.Weights.Phase
