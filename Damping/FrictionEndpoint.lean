module

public import Damping.FrictionCorollary
public import Damping.FrictionTrace
public import Damping.FrictionInverse
public import Damping.SineLift

@[expose] public section

/-!
# The full endpoint assertion for constant friction

The same pair has no global strong solution, its finite solution has no
strong energy trace, and all higher energies diverge in the full left
limit. The tail hypothesis is retained when the normalized construction
is stated using positive-frequency variables.
-/

noncomputable section
open Set Filter Kirchhoff Kirchhoff.Dirichlet
open scoped Topology

namespace Damping.Friction

open Damping.String

variable {ε T c : ℝ} {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}
  {x y : StringSpace} {w : ℝ → ℝ → ℝ}

/-- The two types of terminal conclusions can also be read in graph
spaces, without any infinite sum in the limit tests. -/
theorem Obstruction.graph_limits (h : Obstruction ε T x y w) (hn : NoStrongTrace w T) :
    ∃ P Q : ℝ → ℝ → StringSpace,
      (∀ t ∈ Ico 0 T, PowerFamily (w t) (P t) ∧ PowerFamily (velocity w t) (Q t)) ∧
      ¬ HasGraphTrace T P Q ∧
      ∀ b : ℝ, 0 < b →
        Tendsto (fun t => ‖P t (1/2 + b)‖^2 + ‖Q t b‖^2) (𝓝[<] T) atTop :=
  h.classical.graph_limits h.positive hn h.blowup

/-- Use a normalized solution with no strong energy trace. The two
coordinates of the physical data and the terminal time are explicit. -/
theorem of_normalized_no_trace (he : 0 < ε)
    (hs : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (hw : AllWeights (LogWeights.weight 0) u₀ v₀)
    (hl : Blowup T u v) (hn : NoStrongTrace (wave u) T) :
    ∃ x y : StringSpace, ⇑(sineCoord x) = u₀ ∧ ⇑(sineCoord y) = vel (speed ε) v₀ ∧
      Obstruction ε (Real.sqrt ε * T) x y (wave (posAt (speed ε) u)) ∧
      NoStrongTrace (wave (posAt (speed ε) u)) (Real.sqrt ε * T) ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  obtain ⟨ha,hb⟩ := all_radii_of_weight hw
  have hd := (delta_pos he).le
  obtain ⟨hu,hv⟩ := hs.rapid (fun _ => hd) ha.smooth hb.smooth hs.stiffness_control
  have hg (n : ℕ) : |delta ε| ≤ delta ε * Kirchhoff.freq n := by
    rw [abs_of_nonneg hd]
    exact le_mul_of_one_le_right hd (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hr := hs.smooth_of_rapid hu hv hd hg
  obtain ⟨x,y,hx,hy,hxy⟩ := obstruction_of_normalized he hs ha hb hr hl
  exact ⟨x,y,hx,hy,hxy,transfer_no_trace he hs hu hv hn,hxy.no_global⟩

theorem of_packet (he : 0 < ε)
    (hs : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (hw : AllWeights (LogWeights.weight 0) u₀ v₀)
    (hc : 0 < c) (hp : Packet T u v c) :
    ∃ x y : StringSpace, ⇑(sineCoord x) = u₀ ∧ ⇑(sineCoord y) = vel (speed ε) v₀ ∧
      Obstruction ε (Real.sqrt ε * T) x y (wave (posAt (speed ε) u)) ∧
      NoStrongTrace (wave (posAt (speed ε) u)) (Real.sqrt ε * T) ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  obtain ⟨ha,hb⟩ := all_radii_of_weight hw
  obtain ⟨hu,hv⟩ := hs.rapid (fun _ => (delta_pos he).le) ha.smooth hb.smooth
    hs.stiffness_control
  obtain ⟨hn,hl⟩ := hs.terminal_of_escape hu hv hc hp
  exact of_normalized_no_trace he hs hw hl hn

/-- Direct interface with the cascade before adding the dummy slot.
The input X is the frequency times the displacement, and V is the
velocity in normalized time. -/
theorem of_weighted_modes (he : 0 < ε)
    {X V : ℝ → ℕ → ℝ} (hT : 0 < T) (hx : RapidOn T X) (hv : RapidOn T V)
    (dx : ∀ t ∈ Ico 0 T, ∀ n,
      HasDerivWithinAt (fun s => X s n) (Kirchhoff.freq n * V t n) (Ici 0) t)
    (dv : ∀ t ∈ Ico 0 T, ∀ n, HasDerivWithinAt (fun s => V s n)
      (-(Kirchhoff.freq n * (1 + modalStrain X t)) * X t n - 2 * delta ε * V t n)
      (Ici 0) t)
    (hw : AllWeights (LogWeights.weight 0) (unweight X 0) (Damping.String.slots V 0))
    (hc : 0 < c) (hp : Escape.Escapes (𝓝[<] T) X V c) :
    ∃ x y : StringSpace, ⇑(sineCoord x) = unweight X 0 ∧
      ⇑(sineCoord y) = vel (speed ε) (Damping.String.slots V 0) ∧
      Obstruction ε (Real.sqrt ε * T) x y (wave (posAt (speed ε) (unweight X))) ∧
      NoStrongTrace (wave (posAt (speed ε) (unweight X))) (Real.sqrt ε * T) ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  have hs := solves_of_weighted_modes (γ := fun _ => delta ε) hT hx hv dx dv
  exact of_packet he hs hw hc (hp.congr (Eventually.of_forall (freq_mul_unweight X))
    (Eventually.of_forall fun _ _ => rfl))

/-- The normalized input with both terminal properties on one solution.
The bare spectral Counterexample predicate records only the higher norms. -/
def NormalizedBreakdown (δ : ℝ) : Prop :=
  ∃ (u₀ v₀ : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
    AllWeights (LogWeights.weight 0) u₀ v₀ ∧
    Solves (fun _ => δ) (Ico 0 T) u₀ v₀ u v ∧ Blowup T u v ∧ NoStrongTrace (wave u) T

/-- All quantifiers for the endpoint corollary, including the absence of
a strong energy limit. Every ordered pair is chosen after ε is fixed. -/
theorem for_each_epsilon (h : ∀ δ : ℝ, 0 < δ → NormalizedBreakdown δ) :
    ∀ ε : ℝ, 0 < ε → ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ),
      Obstruction ε T x y w ∧ NoStrongTrace w T ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W := by
  intro ε he
  obtain ⟨u₀,v₀,T,u,v,hw,hs,hl,hn⟩ := h (delta ε) (delta_pos he)
  obtain ⟨x,y,_,_,hxy⟩ := of_normalized_no_trace he hs hw hl hn
  exact ⟨x,y,_,_,hxy⟩

end Damping.Friction
