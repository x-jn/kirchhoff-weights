module

public import Damping.FrictionClassical
public import Damping.FrictionRealization

@[expose] public section

/-!
# The energy-space trace under a change of time

The obstruction to a strong energy trace uses a uniform positive
packet in the normalized coordinates. It is logically separate from
divergence of higher norms.
-/

noncomputable section
open Set Filter Kirchhoff Kirchhoff.Dirichlet
open scoped Topology

namespace Damping.Friction

open Damping.String

variable {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ} {ε T k c : ℝ}

/-- The tail hypothesis on the positive modes before rescaling. -/
def Packet (T : ℝ) (u v : ℝ → ℕ → ℝ) (c : ℝ) : Prop :=
  Escape.Escapes (𝓝[<] T) (fun t n => Kirchhoff.freq n * positiveModes u t n)
    (positiveModes v) c

theorem Packet.scale (hp : Packet T u v c) (hk : 0 < k) :
    Packet (T/k) (posAt k u) (velAt k v) (min 1 (k^2) * c) := by
  unfold Packet at hp ⊢
  have he := (hp.reparam (tends_from_left hk T)).rescale (a := 1) (b := k)
  simp only [one_mul, one_pow] at he
  exact he

theorem Physical.no_trace (he : 0 < ε)
    (h : Physical ε (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (hc : 0 < c) (hp : Packet T u v c) :
    NoStrongTrace (wave u) T := by
  refine (Escape.terminal (u := wave u) h.2.2.start.2 hc hp ?_ ?_
    (fun _ ht q _ => h.wave_domains he hu hv ht q)).1
  · exact fun _ ht n => congrArg (Kirchhoff.freq n * ·) (coeff_wave hu ht n)
  · intro t ht n
    rw [h.wave_velocity he hu hv ht, coeff_wave hv ht]
    rfl

/-- The positive tail is preserved with a possibly smaller fixed mass. -/
theorem no_trace_rescaled (he : 0 < ε)
    (h : Solves (fun _ => delta ε) (Ico 0 T) u₀ v₀ u v)
    (hu : RapidOn T (positiveModes u)) (hv : RapidOn T (positiveModes v))
    (hc : 0 < c) (hp : Packet T u v c) :
    NoStrongTrace (wave (posAt (speed ε) u)) (Real.sqrt ε * T) := by
  have hs := speed_pos he
  have hphys := to_physical he h.2.2.start.2 h
  rw [← scale_interval] at hphys ⊢
  exact hphys.no_trace he (rapid_time hs hu) (rapid_velocity hs hv)
    (mul_pos (by positivity) hc) (hp.scale hs)

variable {w : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

/-- All power vectors of the classical solution can be chosen together
for the displacement and its time derivative. -/
theorem ClassicalString.powers (h : ClassicalString ε T w f g) :
    ∃ P Q : ℝ → ℝ → StringSpace,
      ∀ t ∈ Ico 0 T, PowerFamily (w t) (P t) ∧ PowerFamily (velocity w t) (Q t) := by
  have H : ∀ t : ℝ, ∃ P Q : ℝ → StringSpace,
      t ∈ Ico 0 T → PowerFamily (w t) P ∧ PowerFamily (velocity w t) Q := by
    intro t
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨P,hP⟩ := (exists_powerFamily_iff (f := w t)).mpr fun k => (h.domains t ht k).1
      obtain ⟨Q,hQ⟩ := (exists_powerFamily_iff (f := velocity w t)).mpr
        fun k => (h.domains t ht k).2
      exact ⟨P,Q,fun _ => ⟨hP,hQ⟩⟩
    · exact ⟨0,0,fun h' => (ht h').elim⟩
  choose P Q hPQ using H
  exact ⟨P,Q,hPQ⟩

/-- Terminal statements in L² graph coordinates, including the full left
limits at every strictly positive exponent. -/
theorem ClassicalString.graph_limits (h : ClassicalString ε T w f g) (hT : 0 < T)
    (hn : NoStrongTrace w T)
    (hb : ∀ b : ℝ, 0 < b →
      Tendsto (fun t => normSq (1/2 + b) (w t) + normSq b (velocity w t))
        (𝓝[<] T) atTop) :
    ∃ P Q : ℝ → ℝ → StringSpace,
      (∀ t ∈ Ico 0 T, PowerFamily (w t) (P t) ∧ PowerFamily (velocity w t) (Q t)) ∧
      ¬ HasGraphTrace T P Q ∧
      ∀ b : ℝ, 0 < b →
        Tendsto (fun t => ‖P t (1/2 + b)‖^2 + ‖Q t b‖^2) (𝓝[<] T) atTop := by
  obtain ⟨P,Q,hPQ⟩ := h.powers
  exact ⟨P,Q,hPQ,(noStrongTrace_iff_noGraphTrace hT hPQ).mp hn,
    fun b hb' => (divergence_iff hT hPQ hb').mp (hb b hb')⟩

end Damping.Friction
