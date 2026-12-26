module

public import Damping.TerminalPacket
public import Damping.TerminalRescale
public import Damping.TerminalPrepared

@[expose] public section

/-!
# From finite damped prefixes to singular solutions of the actual string

The first entry point needs the weighted moments of the initial envelope
and a linear damping bound. The second supplies both from the particular
integral criterion and the sparse initial estimate. Neither assumes any
properties of a limiting trajectory.
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff Set Filter
open Damping.String
open scoped Topology

variable {β E G : ℝ} {γ φ : ℝ → ℝ}

namespace Trajectory

variable {P : Approximation β E γ} (S : P.Trajectory)

abbrev time : ℝ := √β * S.T
abbrev displacement : ℝ → ℕ → ℝ := Rescale.X β S.x
abbrev speed : ℝ → ℕ → ℝ := Rescale.V β S.v
abbrev field : ℝ → ℝ → ℝ := wave (unweight S.displacement)

theorem time_pos : 0 < S.time := Rescale.terminal_pos P.hβ.1 S.pos

theorem time_le : S.time ≤ √β * ∑' j, P.hi j :=
  mul_le_mul_of_nonneg_left S.bounded (Real.sqrt_nonneg _)

theorem normalized : Modes 1 γ S.time S.displacement S.speed :=
  S.modes.normalize P.hβ.1

theorem escape : ∃ c > 0, Escape.Escapes (𝓝[<] S.time) S.displacement S.speed c :=
  Rescale.escapes P.hβ.1 (half_pos P.energy_pos) S.escapes

theorem solves : Solves γ (Ico 0 S.time) (unweight S.displacement 0) (slots S.speed 0)
    (unweight S.displacement) (slots S.speed) :=
  solves_of_weighted_modes S.time_pos S.normalized.rapidX S.normalized.rapidV
    S.normalized.dx (S.modes.normalized_dv P.hβ.1)

/-- The zero slot in the count-measure representation vanishes for all times. -/
theorem zero_slot (t : ℝ) :
    unweight S.displacement t 0 = 0 ∧ slots S.speed t 0 = 0 := ⟨rfl,rfl⟩

theorem allWeights (hm : P.Moments φ) :
    AllWeights φ (unweight S.displacement 0) (slots S.speed 0) :=
  hm.allWeights (x := S.x) (v := S.v) S.prepared

theorem energy_physical {t : ℝ} (ht : t ∈ Ico 0 S.time) :
    doubledEnergy S.field t = modalEnergy β S.x S.v (t / √β) / β^2 := by
  have ha : RapidOn S.time (positiveModes (unweight S.displacement)) :=
    S.normalized.rapidX.div_freq
  have hb : RapidOn S.time (positiveModes (slots S.speed)) := S.normalized.rapidV
  have he := S.solves.energy_eq_modal ha hb ht
  have hx : (fun s n => freq n * positiveModes (unweight S.displacement) s n) =
      S.displacement := funext fun s => funext (freq_mul_unweight S.displacement s)
  rw [hx] at he
  exact he.trans (S.modes.energy P.hβ.1 ht)

theorem energy_initial : doubledEnergy S.field 0 = E / β^2 := by
  rw [S.energy_physical ⟨le_rfl,S.time_pos⟩,zero_div,S.initial]

theorem retained {t : ℝ} (ht : t ∈ Ico 0 S.time) :
    doubledEnergy S.field t ∈ Icc (3 * (E / β^2) / 4) (E / β^2) := by
  rw [S.energy_physical ht]
  have h := S.energy (Rescale.time_mem P.hβ.1 ht)
  rw [show 3 * (E / β^2) / 4 = (3 * E / 4) / β^2 by ring]
  exact ⟨div_le_div_of_nonneg_right h.1 (sq_nonneg β),
    div_le_div_of_nonneg_right h.2 (sq_nonneg β)⟩

theorem counterexample (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hm : P.Moments φ) :
    Counterexample γ φ ∧ PhysicalBreakdown γ φ ∧ NoStrongTrace S.field S.time := by
  obtain ⟨c,hc,he⟩ := S.escape
  exact counterexample_of_weighted_modes S.time_pos S.normalized.rapidX S.normalized.rapidV
    S.normalized.dx (S.modes.normalized_dv P.hβ.1) hG hg (S.allWeights hm) hc he

theorem breakdown {Q : Approximation β E (fun _ => 0)} (U : Q.Trajectory)
    (hm : Q.Moments φ) : Weights.Breakdown φ := by
  obtain ⟨c,hc,he⟩ := U.escape
  apply breakdown_of_weighted_modes U.time_pos U.normalized.rapidX U.normalized.rapidV
    U.normalized.dx _ (U.allWeights hm) hc he
  simpa only [mul_zero,zero_mul,sub_zero] using U.modes.normalized_dv Q.hβ.1

end Trajectory

theorem counterexample_of_moments (P : Approximation β E γ)
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n) (hm : P.Moments φ) :
    Counterexample γ φ ∧ PhysicalBreakdown γ φ := by
  obtain ⟨S⟩ := P.extract
  have h := S.counterexample hG hg hm
  exact ⟨h.1,h.2.1⟩

theorem counterexample_of_waits (P : Approximation β E γ) {R a A : ℝ} {U : ℕ → ℝ}
    (hR : 1 ≤ R) (ha : 1 < a) (hA : 1 ≤ A) (hγ : ∀ x ≥ 0, 0 ≤ γ x)
    (hu : ∀ j, U (j+1) ≤ a * U j)
    (hup : ∀ j, ∀ x, 0 ≤ x → x ≤ A * Waits.freq R a j → 1 + γ x ≤ U j)
    (hm : P.Moments φ) : Counterexample γ φ ∧ PhysicalBreakdown γ φ := by
  obtain ⟨G,hG,hg⟩ := damping_bound_of_waits hR ha hA hγ hu hup
  exact P.counterexample_of_moments hG hg hm

theorem counterexample (P : Approximation β E γ) (hγ : RegularDamping γ)
    (hφ : Weight φ) (hfin : Converges γ φ) (h : P.SparseBound φ) :
    Counterexample γ φ ∧ PhysicalBreakdown γ φ := by
  obtain ⟨G,hG,hg⟩ := damping_bound_of_regular hγ
  exact P.counterexample_of_moments hG hg (h.moments hγ hφ hfin)

theorem breakdown_of_moments (P : Approximation β E (fun _ => 0)) (hm : P.Moments φ) :
    Weights.Breakdown φ := by
  obtain ⟨S⟩ := P.extract
  exact S.breakdown hm

theorem breakdown (P : Approximation β E (fun _ => 0)) (hφ : Weight φ)
    (hfin : Converges (fun _ => 0) φ) (h : P.SparseBound φ) : Weights.Breakdown φ := by
  have hγ : RegularDamping (fun _ => 0) := by
    refine ⟨monotoneOn_const, fun _ _ => le_rfl, 0, zero_lt_one, ?_⟩
    intro x _ y _ _
    simp
  exact P.breakdown_of_moments (h.moments hγ hφ hfin)

end Damping.Terminal.Approximation
