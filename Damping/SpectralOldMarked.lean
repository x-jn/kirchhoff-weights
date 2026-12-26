module

public import Weights.ClusterCompare
public import Damping.ArcsEvent

@[expose] public section

/-!
# Time stability at an old marked crossing

Both trajectories use the same spectral parameter at the crossing.
The missing input velocity is controlled from the two section
energies, before applying the single-oscillator comparison. This
avoids any inverse power of a packet width or an initial amplitude.
-/

noncomputable section
namespace Kirchhoff.Weights.Cluster
open Set MeasureTheory
open Damping.Arcs (Control Hit factor factor_nonneg)

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)]
  [∀ j, MeasurableSpace (Ω j)] [∀ j, OpensMeasurableSpace (Ω j)]
  {ν : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (ν j)]
  {β H T M d θ δ u v η m σ t s : ℝ} {p : Curves Ω} {Z Y : ℝ → Curves Ω}
  {A : Finset ι} {L κ : ι → ℝ} {z y : ι → Pair} {f g : Curves Ω} {low j : ι}

def markedFactor (A : Finset ι) (β M δ : ℝ) :=
  1 + (velocityCost β M δ + 1) * (1 + activeFactor A M)

theorem initialGap_chart (hl : low ∈ A) (hj : j ∈ A)
    (ha : ∀ i ∈ A, ‖replaceV low z 0 i - replaceV low y 0 i‖ ≤ d)
    (hθ : θ^2 = 1) (hδ : 0 < δ)
    (hz : δ ≤ θ * ((z low).2 + meanV ν low f))
    (hy : 0 ≤ θ * ((y low).2 + meanV ν low g))
    (hf : ∀ i, ‖f i‖ ≤ κ i) (hg : ∀ i, ‖g i‖ ≤ κ i)
    (hL : ∀ i, 1 ≤ L i) (hM : 0 ≤ M)
    (hm : (∑ i, L i ^ 2 * initialSize z y κ i ^ 2) ≤ M) (β : ℝ) :
    initialGap z y f g j ≤ markedFactor A β M δ * chartGap ν A L κ β d z y f g := by
  have hd := (norm_nonneg _).trans (ha low hl)
  have hκ := fun i => (norm_nonneg _).trans (hf i)
  have hp := passiveGap_nonneg A z y f g hκ hL
  have hb := pathGap_active hκ hL (trimmed_moment low hκ hm) ha f g
  rw [passiveGap_trimmed hl] at hb
  have hv := low_velocity_delta ν low hθ hδ hz hy hf hg hL hM hm β
  let Q := chartGap ν A L κ β d z y f g
  have hdQ : d ≤ Q := (le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_right hp)
  have hA : 0 ≤ activeFactor A M := by unfold activeFactor; positivity
  have hc : |energy ν β z f - energy ν β y g| + baseDistance L κ low z y f g ≤
      (1 + activeFactor A M) * Q := by
    rw [add_mul 1,one_mul]
    unfold baseDistance
    linarith only [hb,hd,mul_le_mul_of_nonneg_left hdQ hA,
      show Q = |energy ν β z f - energy ν β y g| + d + passiveGap A L κ z y f g from rfl]
  have hV : 0 ≤ velocityCost β M δ := by unfold velocityCost; positivity
  have h1 := (active_gap ha j hj).trans
    (add_le_add hdQ (hv.trans (mul_le_mul_of_nonneg_left hc hV)))
  have h2 := (baseDistance_norm low z y f g hκ hL j).trans
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hc)
  refine (add_le_add h1 h2).trans_eq ?_
  change _ = markedFactor A β M δ * Q
  unfold markedFactor
  ring

def markedCost (H T M u v η : ℝ) :=
  factor H T * (u + η * v * (factor H T * M) * T)

theorem OnArc.marked_delta (h : OnArc ν β p Z (Icc 0 T))
    (k : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    {q : Ω j} (hp : 0 ≤ (p j q).2) (hρ : |(p j q).1| ≤ η)
    (hM : ‖Y 0 j q‖ ≤ M) (h₀ : ‖Z 0 j q - Y 0 j q‖ ≤ u)
    (hb : ∀ t ∈ Icc 0 T, |rigidity ν β Z t - rigidity ν β Y t| ≤ v)
    (ht : t ∈ Icc 0 T) :
    ‖Z t j q - Y t j q‖ ≤ markedCost H T M u v η := by
  have hv := (abs_nonneg _).trans (hb t ht)
  have hp' := div_nonneg hp zero_le_two
  have hi := hc.compare hd hp' hp' (h.damped j q) (k.damped j q) hv hb ht
  simp only [sub_self,abs_zero,zero_mul,mul_zero,add_zero] at hi
  have hF := factor_nonneg hc.pos.le T
  have hη := (abs_nonneg _).trans hρ
  refine hi.trans (mul_le_mul_of_nonneg_left (add_le_add h₀ ?_) hF)
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hρ hv) (mul_le_mul_of_nonneg_left hM hF)
    (mul_nonneg hF (norm_nonneg _)) (mul_nonneg hη hv)) (ht.1.trans ht.2)

theorem OnArc.marked_time (h : OnArc ν β p Z (Icc 0 T))
    (k : OnArc ν β p Y (Icc 0 T))
    (hc : Control H T (rigidity ν β Z)) (hd : Control H T (rigidity ν β Y))
    {q : Ω j} (hp : 0 ≤ (p j q).2) (hρ : |(p j q).1| ≤ η)
    (hM : ‖Y 0 j q‖ ≤ M) (h₀ : ‖Z 0 j q - Y 0 j q‖ ≤ u)
    (hb : ∀ t ∈ Icc 0 T, |rigidity ν β Z t - rigidity ν β Y t| ≤ v)
    {τ w : ℝ}
    (hz : Hit T τ w σ m (p j q).1 (fun t => (Z t j q).1) (fun t => (Z t j q).2) t)
    (hy : Hit T τ w σ m (p j q).1 (fun t => (Y t j q).1) (fun t => (Y t j q).2) s) :
    |t-s| ≤ markedCost H T M u v η / m :=
  hz.difference hy (h.damped j q) ((Damping.Arcs.le_amp_fst _ _).trans
    (h.marked_delta k hc hd hp hρ hM h₀ hb hy.mem))

end Kirchhoff.Weights.Cluster

