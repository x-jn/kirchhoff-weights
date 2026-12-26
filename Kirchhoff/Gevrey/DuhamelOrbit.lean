module

public import Kirchhoff.Gevrey.DuhamelComparison
public import Kirchhoff.Gevrey.Orbit

@[expose] public section

/-!
# Passive comparison on the actual integer-frequency orbits

The choice of the threshold is uniform in the rounded frequencies, both
cutoffs, the two waiting schedules and the trial inputs. It uses only the
coarse box. No passive propagation equation is assumed.
-/

noncomputable section
namespace Kirchhoff.Gevrey.Duhamel

open Set Cascade Trial Filter
open Gluing (Pair)

variable {B : Box} {K J : ℕ} {p : Pattern B K} {ε D D' : ℝ}

def PassiveDiff (o o' : Orbit p) (s : Node o.N o.w) (s' : Node o'.N o'.w) (D : ℝ) : Prop :=
  ∀ i : Label, i ∉ activeAt (edge s) →
    Scale.rad B.a B.shift (2 * B.ξ) o.J i.1 * ‖extend (o.x s) i - extend (o'.x s') i‖ ≤ D

theorem Comparison.mono {N N' : ℕ} {w w' : ℕ → ℕ} {β E T : ℝ}
    {x : Table N w Pair} {y : Table N' w' Pair}
    {ω : Mode N → ℝ} {ω' : Mode N' → ℝ} {σ σ' : ℕ → ℝ}
    {s : Node N w} {s' : Node N' w'}
    (h : Comparison β E T ε D ω ω' σ σ' x y s s') (hε : 0 ≤ ε) (hd : D ≤ D') :
    Comparison β E T ε D' ω ω' σ σ' x y s s' := by
  have hu := mul_le_mul_of_nonneg_left hd hε
  refine ⟨h.position.trans hu, h.velocity.trans hu, ?_⟩
  intro U hU hδ t ht
  exact (h.feedback U hU hδ t ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hd _) hε)

abbrev orbitConstant (B : Box) := trialConstant B.β B.E (Far.activeMax B.a B.U)

abbrev orbitRate (o : Orbit p) (s : Node o.N o.w) :=
  Frequencies.ρ o.R p.freq B.a (gen s)

abbrev orbitSlow (B : Box) :=
  Far.slowBound B.β B.E B.a B.U B.D * (3 * B.U / 2)

theorem orbitSlow_pos (B : Box) : 0 < orbitSlow B :=
  mul_pos (Far.slowBound_pos _ _ _ _ B.hD) (by have := B.hU; positivity)

theorem orbit_control (o : Orbit p) (s : Node o.N o.w) :
    Control (orbitConstant B) B.D (profile B.β B.E o.ω o.σ o.x s) :=
  trial_control (o.short.bounds s).control B.hβ.1 B.hD.le

theorem orbit_rate_eq (o : Orbit p) (s : Node o.N o.w) (i : Mode o.N) :
    rates o.ω o.σ s i = orbitRate o s i.val :=
  TrialArc.rate_eq B.a o.he s i

theorem orbit_rate_bounds (o : Orbit p) (s : Node o.N o.w) (i : Label) :
    0 < orbitRate o s i ∧
      orbitRate o s i ≤ (3 * B.U / 2) * (B.a^i.1 / B.a^(gen s)) ∧
      orbitRate o s i ≤ (3 * B.U / 2) * B.a^i.1 := by
  obtain ⟨hl, hu⟩ := o.he.scaled_shape B.ha₀ (gen s) i (p.bounds i).1 (p.bounds i).2
  have ha := B.ha₀
  have hL := B.hL
  have hU := B.hU
  exact ⟨lt_of_lt_of_le (by positivity) hl, hu, hu.trans
    (mul_le_mul_of_nonneg_left (div_le_self (by positivity) (one_le_pow₀ B.ha.le))
      (by positivity))⟩

abbrev OrbitMoments (B : Box) (ε : ℝ) (J : ℕ) :=
  Moments B.a B.shift B.r (2 * B.ξ) (3 * B.U / 2) (orbitSlow B)
    (orbitConstant B) B.D ε J

theorem eventually_orbit_moments (B : Box) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, OrbitMoments B ε J :=
  eventually_moments B.ha B.hshift B.hratio B.hr (by linarith [B.hξr, B.hξ])
    (by have := B.hU; positivity) (orbitSlow_pos B).le _ _ hε

theorem orbit_paired (h : OrbitMoments B ε J)
    (o o' : Orbit p) (hJ : o.J = J) (hJ' : o'.J = J) (hR : o.R = o'.R)
    (s : Node o.N o.w) (s' : Node o'.N o'.w) (he : edge s = edge s')
    (D : ℝ) (hD : 0 ≤ D) (hd : PassiveDiff o o' s s' D) :
    Comparison B.β B.E B.D ε D o.ω o'.ω o.σ o'.σ o.x o'.x s s' := by
  have hr' (i : Mode o'.N) : rates o'.ω o'.σ s' i = orbitRate o s i.val := by
    rw [orbit_rate_eq, orbitRate, orbitRate, hR, gen, gen, he]
  have hx : o.data.R = B.rad J := by change B.rad o.J = B.rad J; rw [hJ]
  have hy : o'.data.R = B.rad J := by change B.rad o'.J = B.rad J; rw [hJ']
  refine h.paired (le_max_left o.N o'.N) (le_max_right o.N o'.N) he (orbit_control o s)
    (orbit_control o' s') (orbitRate o s) (orbit_rate_eq o s) hr'
    (fun i _ => (orbit_rate_bounds o s i.val).1.le)
    (fun i _ => (orbit_rate_bounds o s i.val).2.2) o.mem o'.mem hx hy hD ?_
  intro i hi
  rw [← hJ]
  exact hd i.val (mem_passiveSet.mp hi)

theorem orbit_consecutive (h : OrbitMoments B ε J)
    (o : Orbit p) (hJ : o.J = J) (s t : Node o.N o.w) (hst : Step s t) :
    Comparison B.β B.E B.D ε (B.tol J (gen s)) o.ω o.ω o.σ o.σ o.x o.x s t := by
  have hx : o.data.R = B.rad J := by change B.rad o.J = B.rad J; rw [hJ]
  refine h.consecutive B.ha (orbitSlow_pos B).le hst (orbit_control o s)
    (orbit_control o t) (orbitRate o s) (orbit_rate_eq o s)
    (fun i _ => (orbit_rate_bounds o s i.val).1.le)
    (fun i _ => (orbit_rate_bounds o s i.val).2.2) o.mem hx ?_
  intro i _
  rw [orbitSlow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (orbit_rate_bounds o s i.val).2.1
    (Far.slowBound_pos _ _ _ _ B.hD).le

theorem eventually_paired (p : Pattern B K) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ o o' : Orbit p, o.J = J → o'.J = J → o.R = o'.R →
      ∀ (s : Node o.N o.w) (s' : Node o'.N o'.w), edge s = edge s' →
      ∀ D : ℝ, 0 ≤ D → PassiveDiff o o' s s' D →
        Comparison B.β B.E B.D ε D o.ω o'.ω o.σ o'.σ o.x o'.x s s' :=
  (eventually_orbit_moments B hε).mono fun _ h => orbit_paired h

theorem eventually_consecutive (p : Pattern B K) (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ o : Orbit p, o.J = J →
      ∀ s t : Node o.N o.w, Step s t →
        Comparison B.β B.E B.D ε (B.tol J (gen s)) o.ω o.ω o.σ o.σ o.x o.x s t :=
  (eventually_orbit_moments B hε).mono fun _ h => orbit_consecutive h

#print axioms eventually_paired
#print axioms eventually_consecutive

end Kirchhoff.Gevrey.Duhamel
