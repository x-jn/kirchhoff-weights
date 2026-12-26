module

public import Unified.PacketArcRows
public import Unified.PacketArcNearby
public import Unified.PacketArcRadii
public import Weights.ClusterPrescribed

@[expose] public section

/-!
# Actual packet output on an arbitrary edge

The price is paid with the local time scale even on the
retained part of the clock.
-/

noncomputable section

namespace Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem

open Set MeasureTheory Cascade Cascade.EdgeTypes Cascade.EdgeSampling Cascade.Factors
open Cascade.MarkTemplates Cascade.UniformInverse Weights.Inverse Arc
open Weights.Cluster (Band Packets tolerance energyFactor reading driftPrice)
open scoped Classical

variable {p M : ℕ} [NeZero p] {c : Clock Bool p M}
    {a f g β E δ D μ H d ξ R ψ A R₀ : ℝ} {B : Fin 4 → Return}
    {y : Key → Pair} {T₀ : Key → ℝ} {P : CutAssembly.System a f g β E y T₀}
    {b : Values p} {hf : ∀ r, (P r).b.frame = CutFrame.frame r}
    {τ : ℕ → ℝ} {e : Fin M} {i j : c.Time e}
    {D₀ : support M → Weights.Cluster.Param} {r : support M → ℝ}
    {ν : ∀ k, Measure (Band (D₀ k) (r k))} [∀ k, IsProbabilityMeasure (ν k)]
    {sys : c.PacketSystem D₀ r ν} {z : c.Path} {κ : ℕ → Packets D₀ r → ℝ}
    {α W ε K : ℝ}

local notation "n₀" => c.stamp e i
local notation "β₀" => (β,E)
local notation "s₀" => UniformInverse.Profile.weight α (Wiring.external I (c.m.kind e)) i.val
local notation "z₀" => signedPath P b hf (c.m.kind e) i.val

variable {X : Type*} [TopologicalSpace X] {path : X → c.Path}
    {stop : X → ℕ → Packets D₀ r → ℝ}
    {L : ℕ → support M → ℝ} {J C δ' : ℝ}




variable {t : X} {cut : support M → ℝ}
local notation "q₀" => sys.sourceParams (path t) (stop t) e i

set_option maxHeartbeats 550000 in
theorem Trials.packet_output
    (q : sys.Trials path stop L H J C)
    (hstop : sys.Stops path τ (fun _ => d) (fun _ => ξ) stop)
    (ha : 0 < a) (hc : CutAssembly.selectedFamily P B δ D μ b hf)
    (hδ : 0 < δ) (hd : d ≤ δ) (hsrc : Sources P b hf R) (hτ : c.Centers P b hf τ)
    (hnom : c.Nominal β E δ H (localFreq a f g b) sys.θ (fun _ => sys.T)
      τ (fun _ => d) (fun _ => ξ) (fun l k => signedPath P b hf (c.m.kind l) k.val))
    (hθ : ∀ n ≤ c.N, sys.θ n = 1)
    (hE : 0 ≤ E) (hβ₁ : β ≤ 1) (hr : Damping.Arcs.Radius β E δ H sys.T d ξ ψ)
    (hs : ψ ≤ R) (hH : 2 ≤ H)
    (hj : j.val = i.val+1) (hz : c.Matches (path t))
    (hq : dist (q₀) β₀ ≤ ψ) (hy : ‖(path t).1 e i - z₀‖ ≤ ψ)
    (hk : 1 ≤ H*(q₀).1) (hb : (q₀).1 ≤ H)
    (hmargin : δ'^2 + energyFactor sys.β H * (∑ j, tolerance (r j)) ≤ c.margin sys.β (path t) n₀)
    (ht : tolerance (r (c.marked sys.start n₀)) ≤ δ')
    (hA : 0 ≤ A) (hD : ∀ k, 0 ≤ (D₀ k).2 * sys.ρ n₀)
    (hu : ∀ k, 1 ≤ r k) (hω : ∀ k, |(D₀ k).1| ≤ A * r k)
    (hp : ∀ k : support M, k.val ∉ activeAt e.val → ‖c.read n₀ k.val (path t)‖ ≤ 2 * cut k)
    (he : ∀ k, tolerance (r k) ≤ cut k) (hcut : ∀ k, cut k ≤ 1)
    (hm : ∑ k, r k * cut k ≤ 1)
    (hrate : ∀ k ∈ activeAt e.val, |sys.labelRate n₀ k| ≤ H)
    (hdrag : ∀ k ∈ activeAt e.val, sys.labelDrag n₀ k ∈ Icc 0 H)
    (hρ : ∀ k ∈ activeAt e.val, |sys.labelRate n₀ k - localFreq a f g b e.val k| ≤ ε)
    (hd' : ∀ k ∈ activeAt e.val, sys.labelDrag n₀ k ≤ ε)
    (hunit : |sys.ρ n₀| ≤ 1) (hspeed : sys.ρ n₀ ≤ ε) (α : ℝ) :
    OutputComparison (UniformInverse.Profile.weight α (Wiring.external I (c.m.kind e)) i.val)
      ((path t).1 e i) (c.report (sys.response (path t) (stop t)) e i)
      (((signedCut P (c.m.kind e)).F (activeParameter a f g b (c.m.kind e) (q₀)) i.val)
        ((path t).1 e i)) (ε * packetNew A H sys.T ξ) := by
  have hi : n₀ < c.N := (c.stamp_succ e hj).symm.trans_le (c.stamp_le e j)
  have h := q.face hstop t e hj hH hunit hrate hdrag
  have hθ₀ := q.sign n₀ hi.le
  obtain ⟨y,v,href⟩ := hnom e i j hj
  have hdist := hq
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hdist
  have hxy (k : activeAt e.val) (_hu : k ≠ c.inputAxis e i) :
      ‖ActiveSlots.pad (c.retainActive e i) ((path t).1 e i) k -
        ActiveSlots.pad (c.retainActive e i) z₀ k‖ ≤ 2*ψ :=
    (c.pad_gap e i _ _ k).trans (hy.trans (by linarith only [hr.pos]))
  have hcard : (activeAt e.val).card ≤ 3 := by rw [active_card]; split <;> decide
  obtain ⟨w⟩ := ideal_nearby href hcard hθ₀ hE hδ hβ₁ hr hxy
    (max_le_iff.mp hdist).1 (max_le_iff.mp hdist).2 hk hb
  let K := driftPrice (Damping.Arcs.ceiling H) sys.T A
  have hu₀ := ((q.scale t).unit _ hi).le
  have hε := hu₀.trans hspeed
  have hε' : ε ≤ max 1 K * ε := le_mul_of_one_le_left hε (le_max_left ..)
  refine q.new_row (ε := max 1 K * ε) ha hc hδ hd hsrc hτ t hj hz (hθ _ hi.le)
    (hθ _ hi) h (hq.trans hs) (hy.trans hs) w hmargin ht
    (fun k hl => (hρ k hl).trans hε') (fun k hl => (hd' k hl).trans hε') ?_ ?_
  · intro s hv
    exact (q.offset_source t e hj h hH hA hD ((le_abs_self _).trans hunit) hu hω
      hp he hcut hm s hv).trans
      (mul_le_mul (le_max_right ..) hspeed hu₀ (zero_le_one.trans (le_max_left ..)))
  · exact le_of_eq (by unfold packetNew K; ring)

end Kirchhoff.Unified.Stage.Restore.Clock.PacketSystem
