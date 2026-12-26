module

public import Kirchhoff.Gevrey.ComparePassiveInterval
public import Kirchhoff.Gevrey.ComparePassiveOrbit
public import Kirchhoff.Gevrey.PhysicalBandProduct
public import Kirchhoff.Gevrey.MeanTransferOrbit

@[expose] public section

/-!
# Uniform observations for comparison of actual capped orbits
-/

noncomputable section
namespace Kirchhoff.Gevrey.ComparePassive

open Cascade Cascade.Trial Aligned Finset
open Cascade.Directions (Plane Pair)

variable {m W L N N' K J : ℕ} {w v v' : ℕ → ℕ} {B : Box} {b C D : ℝ}
  {s u t : Node L w} {i : Mode L}

open Filter Cascade.MarkedFrames Cascade.Trial.ArcTable

variable {p : Pattern B K}

/-- Uniform exterior seed estimate, including both the sample and the
active error at the trial in the box. -/
theorem endpoint_bound (o : Orbit p) (href : o.data.EndpointBounds)
    (hC : 2 ≤ C) (s : Node o.N o.w) (hs : Endpoint s) (i : Mode o.N)
    (hi : i.val ∈ activeAt (edge s)) (he : i.val ∉ supportAt (chart s)) :
    ‖o.x s i‖ ≤ C * Real.exp (-B.α * depth s) := by
  rw [support_chart,Finset.mem_insert,Finset.mem_singleton,not_or] at he
  have hz := href s hs i hi he.1
  rw [ite_eq_right he.2,zero_sub,norm_neg] at hz
  have ha := o.data.active o.mem s i hi he.1
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add ha hz).trans
  rw [← two_mul, Data.scale,ite_eq_right he.2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (Scale.eps_le_one o.J)).trans hC)
    (Real.exp_pos _).le

/-- Use the actual short arc, including the stored stopping time, to
control a slow mode through an unpaired return. -/
theorem slow_bound (o : Orbit p) (hC : Scale.slowCost B ≤ C)
    (s t : Node o.N o.w) (hst : Step s t) (i : Mode o.N) (hi : i.val.1 < gen s)
    (z : Pair) (hz : ‖z‖ ≤ B.rad o.J i.val.1) :
    ‖o.transfer (stamp s) i z - z‖ ≤ C * (B.a^i.val.1 / B.a^gen s) * B.rad o.J i.val.1 := by
  have hu : Clipping.Slow o.data o.transfer :=
    p.slow_of_short o.he (time := fun _ => o.time) o.short
  apply (hu s t hst i hi z hz).trans
  rw [Data.slow]
  have h := Scale.slowCost_bound (J := o.J) (N := o.N) (w := o.w) p o.he (gen s) i.val
  have := B.ha₀
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
    (Scale.rad_pos ..).le


/-- Product hypotheses are purely one-orbit statements. In particular
there is no continuity hypothesis on a choice of a fixed point. -/
theorem regular (o : Orbit p) (hstd : o.Standard b)
    (hw : Scale.Waits B.a B.shift K o.J o.w) (href : o.data.EndpointBounds)
    (hC : 2 ≤ C) (hs : Scale.slowCost B ≤ C)
    (hp : PhysicalBand.Subproducts K o.transfer o.divisors C)
    (hf : o.FarBounds) : Regular B K o.J b C (row o) where
  pos := p.pos
  waits := hw
  cap := fun s i hi => o.data.passive o.mem s i hi
  value := hstd.value
  det := fixedTransfer_det B.β B.E o.ω o.σ (fun _ => o.time) o.x
  unit := selected_unit p.route
  divisors := PhysicalBand.divisors_ge p.route K o.transfer
  products := hp
  endpoint := endpoint_bound o href hC
  slow := slow_bound o hs
  far := fun s i hi h => toEnd_of_far (B := B) (J := o.J) (F := o.transfer)
    (s := s) (i := i) p.pos (by linarith : 1 ≤ C) hf hi h

theorem eventually_regular (p : Pattern B K) (b : ℝ)
    (hp : ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ o in Orbit.large p,
      PhysicalBand.Subproducts K o.transfer o.divisors M)
    (hf : ∀ᶠ o in Orbit.large p, o.FarBounds) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ o in Orbit.large p,
      o.Standard b → Regular B K o.J b C (row o) := by
  obtain ⟨M,hM,hp⟩ := hp
  refine ⟨max M (max 2 (Scale.slowCost B)),hM.trans (le_max_left ..),?_⟩
  intro C hC
  obtain ⟨hMC,hC⟩ := max_le_iff.mp hC
  obtain ⟨hc,hs⟩ := max_le_iff.mp hC
  filter_upwards [hp,hf,
    (Orbit.tendsto_J p).eventually (Scale.eventually_waits B.ha B.hshift B.hratio K),
    (Orbit.tendsto_J p).eventually (ActiveInverse.eventually_endpoints p zero_lt_one)]
    with o hm hfar hw he hstd
  apply regular o hstd (hw o.w o.hw) _ hc hs (hm.mono hMC) hfar
  have h := he o.R o.N o.w o.hw
  rw [one_mul] at h
  exact h.endpoints B.hα.le rfl (Scale.eps_pos _).le le_rfl

#print axioms eventually_regular

end Kirchhoff.Gevrey.ComparePassive
