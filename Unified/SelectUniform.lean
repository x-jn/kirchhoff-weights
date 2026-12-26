module

public import Unified.SelectSamples

@[expose] public section

/-!
# Uniform approximation of a variable outgoing wait

The required accuracy is fixed first. A single count threshold and
one common one-step tolerance suffice for every observation of every
elliptic mark of the prepared route.
-/

noncomputable section
namespace Kirchhoff.Unified.Select.Trial

open Cascade Cascade.Directions Cascade.Products Cascade.PassiveRoute
open Gevrey.MovingProduct Gevrey.MovingSpectrum Weights.Phase Filter Finset
open scoped Topology Classical

variable {ι : Type*} {l : Filter ι} {r : HalfStay.Route} {K : ℕ}
    {B q ε τ : ℝ} {X : ι → Trial} {δ : ι → ℝ}

theorem variation_of_phase (D J : Op) (u v : ℝ) :
    ‖D * Elliptic.turn J u - D * Elliptic.turn J v‖ ≤
      ‖D‖ * ((1 + ‖J‖) * |v-u|) := by
  rw [← mul_sub,abs_sub_comm]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
    (Gevrey.Causal.turn_lipschitz ..) (norm_nonneg _))

theorem accurate (hr : Prepared r K) (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (h : ∀ a, (X a).Regular r K B q (δ a)) (hd : Tendsto δ l (𝓝 0))
    (hn : Tendsto (fun a => (X a).n) l atTop) (hε : 0 < ε) (hτ : 0 < τ) :
    ∀ᶠ a in l, (X a).Accurate r ε τ := by
  have ho := samples hB hq hu h hd hn
  apply ho.assemble hr
  intro d hd'
  let L := Samples.atData l r (fun a => (X a).i) (fun a => 2*(X a).m) d
  have hl : L ≤ l := inf_le_left
  have heq : ∀ᶠ a in L, (X a).data r = d := Samples.same l r _ _ d
  have hU : ∀ᶠ a in L, r.U (X a).i (X a).m = d.U := by
    filter_upwards [heq] with a ha
    rw [← (X a).period r,ha]
  by_cases hh : d.hyper
  · filter_upwards [hU] with a ha
    exfalso
    apply (h a).ell
    rw [HalfStay.Route.H,ha]
    exact hh
  have hv := hr.returns.mem hd'
  have hp : Near L (fun a => (X a).n) (fun a => (X a).P) (fun _ => d.U) := by
    intro t ht
    filter_upwards [hU,(hd.eventually (ge_mem_nhds ht)).filter_mono hl] with a ha hu' j hj
    rw [← ha]
    exact ((h a).near _ hj).trans hu'
  have hpr : Near L (fun a => (X a).n) (fun a => reverseOp (X a).P (X a).n)
      (fun _ => d.target) := by
    intro t ht
    filter_upwards [heq,hp _ ht] with a ha hp' j hj
    have hdo : d.out := ha ▸ (X a).out r
    rw [HalfStay.Data.target,ite_eq_left hdo,reverseOp,norm_adjugate_sub,mirror]
    exact hp' _ (by omega)
  have hm : Family L d (fun a => (X a).half r) := ho.family hr hd'
  have hs := phase_period hm hh hpr ((tails (l := l) hB hq hu h).mono hl)
  have hturn := (hs.abs.const_mul (1 + ‖Elliptic.J d.U‖)).const_mul ‖d.limit.D‖
  simp only [abs_zero,mul_zero] at hturn
  obtain ⟨ρ,C,hC⟩ := elliptic_box (hv.elliptic hh).elliptic
  have hc : 0 < C := zero_lt_one.trans_le hC.one
  have ha : 0 < min ρ (τ/C) := lt_min hC.radius (by positivity)
  have hs' := (ho.outgoing hr (fun a => (h a).ell) (half_pos hε)).filter_mono hl
  filter_upwards [heq,hU,hs',hp _ ha,hturn.eventually (ge_mem_nhds (half_pos hε))]
    with a had hau hout hap hturn'
  refine ⟨fun j hj => ?_,?_⟩
  · rw [hau]
    have hb := le_min_iff.mp (hap _ hj)
    exact (hC.angle hb.1 (show ‖d.U - d.U‖ ≤ ρ by simpa using hC.radius.le)).trans
      ((le_div_iff₀' hc).mp hb.2)
  · have hD : r.model.D (X a).i (2*(X a).m) = d.limit.D :=
      congrArg (fun y : HalfStay.Data => y.limit.D) had
    change ‖r.model.D (X a).i (2*(X a).m) * Elliptic.turn (Elliptic.J (r.U (X a).i (X a).m))
      (((X a).half r).phase ((X a).data r)) -
        segment (X a).T (X a).s ((X a).n+1)‖ ≤ ε/2 at hout
    rw [hD,hau,had] at hout
    rw [hD,hau,accumulated,← chronological _ _ (h a).unit]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (d.limit.D * Elliptic.turn
      (Elliptic.J d.U) (((X a).half r).phase d)) _).trans ?_
    exact (add_le_add ((variation_of_phase ..).trans hturn') hout).trans_eq (add_halves ε)

/-- A quantitative uniform form with no observation index in the
choice of either threshold. -/
theorem uniform (hr : Prepared r K) (hB : 0 ≤ B) (hq : 0 ≤ q) (hu : q < 1)
    (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ L : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ x : Trial, L ≤ x.n →
      x.Regular r K B q b → x.Accurate r ε τ := by
  by_contra! hf
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hn hx hbad using fun n => hf n (b n) (by unfold b; positivity)
  have hn' : Tendsto (fun a => (x a).n) atTop atTop :=
    tendsto_atTop_mono hn tendsto_id
  obtain ⟨a,ha⟩ := (accurate hr hB hq hu hx hb hn' hε hτ).exists
  exact hbad a ha

end Kirchhoff.Unified.Select.Trial
