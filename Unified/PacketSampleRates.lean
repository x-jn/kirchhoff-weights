module

public import Unified.PacketSampleView
public import Damping.TransferRounding
public import Damping.SparseBox
public import Damping.UniquenessPad
public import Weights.ClusterClock

@[expose] public section

/-!
# Central frequency and damping in the generation clock

The central damping is read at the actual frequency. The cap on
active frequencies gives its estimate without an error from a
modulus of continuity of the damping.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open MeasureTheory Set Cascade Cascade.Factors Weights.Cluster
open Damping.Clusters.Narrow (centres)
open Damping.Transfer.Modal (relative decay relative_error)
open Damping.Waits (nodeGen_of_edge clock_le_err err_pos)

variable {σ : Type} {p M : ℕ} [NeZero p] {cl : Clock σ p M}
    {a R β A L H : ℝ} {γ : ℝ → ℝ} {ω : Label → ℝ}
    {r : support M → ℝ} {U S W : ℕ → ℝ}
    {ν : ∀ l, Measure (Band (centres β γ ω (support M) l) (r l))}
    [∀ l, IsProbabilityMeasure (ν l)]
    (g : cl.PacketSystem (centres β γ ω (support M)) r ν)

omit [∀ l, IsProbabilityMeasure (ν l)] in
theorem sample_rates (hρ : g.ρ = timeUnit a R cl.short cl.long cl.out)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1)
    {l : Label} (hl : l ∈ activeAt e.val) :
    let t := cl.stamp e i
    g.labelRate t l = relative a R (e.val/4) ω l ∧
    g.labelDrag t l = decay a R β (e.val/4) ω γ l := by
  let j : support M := ⟨l,active_subset e.isLt hl⟩
  dsimp only
  rw [labelRate,labelDrag,hρ,timeUnit,
    nodeGen_of_edge _ _ _ (cl.stamp_mem e i).1 (cl.stamp_lt hk)]
  change byLabel _ j.val = _ ∧ byLabel _ j.val = _
  rw [byLabel_apply,byLabel_apply]
  change ω l * (Damping.Waits.freq R a (e.val/4))⁻¹ = _ ∧
    2 * Real.sqrt β * γ (ω l) * (Damping.Waits.freq R a (e.val/4))⁻¹ / 2 = _
  constructor
  · exact (div_eq_mul_inv ..).symm
  unfold decay
  rw [div_eq_mul_inv (Real.sqrt β * γ _)]
  ring

omit [∀ l, IsProbabilityMeasure (ν l)] in
theorem sample_bounds {f h : ℝ} {b : Factors.Values p}
    (hρ : g.ρ = timeUnit a R cl.short cl.long cl.out)
    (hf : Damping.Sparse.FrequencyBox a R β A L H ω γ U S W)
    (hω : ∀ l, |ω l - R * Ω a f h b l| ≤ 1)
    (e : Fin M) {i k : cl.Time e} (hk : k.val = i.val+1)
    {l : Label} (hl : l ∈ activeAt e.val) :
    let t := cl.stamp e i
    let ε := Stage.radius a R U cl.short cl.long cl.out t
    |g.labelRate t l| ≤ H ∧ g.labelDrag t l ∈ Icc 0 H ∧
      |g.labelRate t l - localFreq a f h b e.val l| ≤ ε ∧ g.labelDrag t l ≤ ε := by
  have hb := hf.boxes M e.val
  have hj := active_subset e.isLt hl
  have hr := (hb.active hj hl).trans hb.bound
  obtain ⟨hx,hv⟩ := g.sample_rates hρ e hk hl
  dsimp only
  rw [hx,hv,Stage.radius,nodeGen_of_edge _ _ _ (cl.stamp_mem e i).1 (cl.stamp_lt hk)]
  refine ⟨hr,⟨?_,(hb.shear hj).trans hr⟩,?_,?_⟩
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hb.sign _ hj))
      (Damping.Waits.freq_pos hb.schedule.rpos hb.schedule.apos _).le
  · exact (relative_error hb.schedule zero_le_one hω e.val l).trans_eq (one_mul _)
  simpa only [Damping.Transfer.Modal.cost,ite_eq_left hl,mul_one] using hb.drag_cost hj

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
