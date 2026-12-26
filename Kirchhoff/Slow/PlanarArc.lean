module

public import Kirchhoff.Certificate.ArcBounds
public import Kirchhoff.Certificate.WordIntegrals
public import Kirchhoff.Slow.Arc
public import Kirchhoff.Slow.Section

@[expose] public section

/-!
# Planar reference arcs in rotating coordinates

At zero detuning either modal pair may play the role of the duplicated
oscillator. The slow pair is constant along the whole reference arc. The
coefficient, first event and integrated rates are those of the original
two-mode solution on the positive section, including an open neighborhood
of the closed certificate rectangles.
-/

noncomputable section

open Real Set

namespace Kirchhoff.Slow.PlanarArc

open Certificate.Physical

/-- Duplicated mode in the two possible splittings. -/
def index : Section.Side → Fin 2
  | .low => 0
  | .high => 1

/-- Unduplicated mode. -/
def other (k : Fin 2) : Fin 2 := if k = 0 then 1 else 0

@[simp] theorem other_other (k : Fin 2) : other (other k) = k := by
  fin_cases k <;> rfl

/-- The reference arc lifted with the constant slow parameter η. -/
def curve (k : Fin 2) (z η : Point) (t : ℝ) : Rotation.State :=
  ((phasePair k (z, t), η), phasePair (other k) (z, t))

@[simp] theorem curve_slow (k : Fin 2) (z η : Point) (t : ℝ) :
    (curve k z η t).1.2 = η := rfl

@[simp] theorem lowPair_curve (s : Section.Side) (z η : Point) (t : ℝ) :
    Section.lowPair s (curve (index s) z η t) = (x (z, t), p (z, t)) := by
  cases s <;> rfl

@[simp] theorem highPair_curve (s : Section.Side) (z η : Point) (t : ℝ) :
    Section.highPair s (curve (index s) z η t) = (y (z, t), v (z, t)) := by
  cases s <;> rfl

theorem base_curve (k : Fin 2) (z η : Point) (t : ℝ) :
    Rotation.base (1 / 2000) (curve k z η t).1.1 (curve k z η t).2 = along z t := by
  rw [along, c_eq, add_assoc]
  fin_cases k
  · rfl
  · exact congrArg ((1 / 2000 : ℝ) + ·) (add_comm (y (z, t) ^ 2) (x (z, t) ^ 2))

variable {i : Fin 91} {full : Bool} {z : Point}

theorem curve_zero (hz : z ∈ domain) (s : Section.Side) (η : Point) :
    curve (index s) z η 0 = Section.embed s (1 / 2000) (1001 / 2000) (0, z, η) := by
  have h : 0 < Section.position (1 / 2000) (1001 / 2000) z := by
    rw [Section.position_fixed]
    exact hz
  refine Eq.trans ?_ (Section.embed_zero s (z := (z, η)) (β := 1 / 2000)
    (E := 1001 / 2000) (by norm_num) h).symm
  simp only [Section.position_fixed, curve, phasePair, path_zero]
  cases s <;> rfl

theorem phasePair_deriv (k : Fin 2) (z : Point) (t : ℝ) :
    HasDerivAt (fun s => phasePair k (z, s))
      (Rotation.osc (frequencies k) (along z t) (phasePair k (z, t))) t := by
  obtain ⟨hx, hv⟩ := Modal.hasDerivAt_field_iff.mp (path_deriv z t)
  exact (hx k).prodMk (hv k)

theorem curve_deriv (k : Fin 2) (z η : Point) (t : ℝ) :
    HasDerivAt (curve k z η)
      (Rotation.planar (1 / 2000) (frequencies k) (frequencies (other k))
        (curve k z η t)) t := by
  simp only [Rotation.planar, base_curve]
  exact ((phasePair_deriv k z t).prodMk (hasDerivAt_const t η)).prodMk
    (phasePair_deriv (other k) z t)

theorem valid_of_pos (hz : z ∈ domain) (hq : 0 < Coordinates.sq z)
    (k : Fin 2) (η : Point) (t : ℝ) : (0, curve k z η t) ∈ Rotation.valid :=
  Rotation.valid_zero (phase_sq_pos_of_mem hz hq k t).ne'

theorem solves_of_pos (hz : z ∈ domain) (hq : 0 < Coordinates.sq z)
    (k : Fin 2) (η : Point) (δ T : ℝ) :
    Arc.Solves (1 / 2000) (frequencies k) (frequencies (other k)) δ 0 (curve k z η) T := by
  intro t _
  have hw := valid_of_pos hz hq k η t
  refine ⟨hw, ?_⟩
  rw [Rotation.field_expand _ _ _ _ _ _ hw.1.ne' hw.2.ne']
  simpa using curve_deriv k z η t

theorem solves (hz : Certificate.Section.InBox i full z.1 z.2)
    (k : Fin 2) (η : Point) (δ T : ℝ) :
    Arc.Solves (1 / 2000) (frequencies k) (frequencies (other k)) δ 0 (curve k z η) T :=
  solves_of_pos (z := z) hz.x_pos (lt_trans (by norm_num) hz.high_pair) k η δ T

theorem integrated_zero_of_pos (hz : z ∈ domain) (hq : 0 < Coordinates.sq z)
    (k : Fin 2) (η : Point) (δ T : ℝ) :
    Arc.integrated (1 / 2000) (frequencies k) (frequencies (other k)) δ 0
      (curve k z η) T =
      (phaseC z T k * η.2, -phaseD z T k * sin η.1 * cos η.1) := by
  simpa only [base_curve, curve_slow] using!
    (solves_of_pos hz hq k η δ T).integrated_zero

theorem integrated_zero (hz : Certificate.Section.InBox i full z.1 z.2)
    (k : Fin 2) (η : Point) (δ T : ℝ) :
    Arc.integrated (1 / 2000) (frequencies k) (frequencies (other k)) δ 0
      (curve k z η) T =
      (phaseC z T k * η.2, -phaseD z T k * sin η.1 * cos η.1) :=
  integrated_zero_of_pos (z := z) hz.x_pos (lt_trans (by norm_num) hz.high_pair) k η δ T

theorem increment_zero_of_pos (hz : z ∈ domain) (hq : 0 < Coordinates.sq z)
    (k : Fin 2) (δ : ℝ) {η a : Point}
    {ζ : Arc.Data → ℝ → Rotation.State} {τ : Arc.Data → ℝ}
    (hζ : ζ (0, a, η) = curve k z η) (hτ : τ (0, a, η) = time z) :
    Arc.increment (1 / 2000) (frequencies k) (frequencies (other k)) δ ζ τ 0 a η =
      (phaseC z (time z) k * η.2,
        -phaseD z (time z) k * sin η.1 * cos η.1) := by
  rw [Arc.increment, hζ, hτ]
  exact integrated_zero_of_pos hz hq k η δ _

theorem increment_zero (hz : Certificate.Section.InBox i full z.1 z.2)
    (k : Fin 2) (δ : ℝ) {η a : Point}
    {ζ : Arc.Data → ℝ → Rotation.State} {τ : Arc.Data → ℝ}
    (hζ : ζ (0, a, η) = curve k z η) (hτ : τ (0, a, η) = time z) :
    Arc.increment (1 / 2000) (frequencies k) (frequencies (other k)) δ ζ τ 0 a η =
      (phaseC z (time z) k * η.2,
        -phaseD z (time z) k * sin η.1 * cos η.1) := by
  rw [Arc.increment, hζ, hτ]
  exact integrated_zero hz k η δ _

/-- At zero detuning, any solution with the same entry state agrees with
the reference arc on its entire time interval, even if it was constructed
using an extension of the vector field. -/
theorem eqOn_curve (k : Fin 2) (z η : Point) {δ T : ℝ} {γ : ℝ → Rotation.State}
    (hγ : Arc.Solves (1 / 2000) (frequencies k) (frequencies (other k)) δ 0 γ T)
    (h0 : γ 0 = curve k z η 0) : EqOn γ (curve k z η) (uIcc 0 T) := by
  have hs : ContDiff ℝ 1
      (Rotation.planar (1 / 2000) (frequencies k) (frequencies (other k))) := by
    unfold Rotation.planar Rotation.base Rotation.osc
    fun_prop
  refine Modal.eqOn_of_locallyLipschitz hs.locallyLipschitz ordConnected_uIcc ?_
    (fun t _ => curve_deriv k z η t) left_mem_uIcc h0
  intro t ht
  obtain ⟨hv, hd⟩ := hγ t ht
  rw [Rotation.field_expand _ _ _ _ _ _ hv.1.ne' hv.2.ne'] at hd
  simpa using hd

theorem eqOn_embed (hz : z ∈ domain) (s : Section.Side) (η : Point)
    {δ T : ℝ} {γ : ℝ → Rotation.State}
    (hγ : Arc.Solves (1 / 2000) (frequencies (index s)) (frequencies (other (index s))) δ 0 γ T)
    (h0 : γ 0 = Section.embed s (1 / 2000) (1001 / 2000) (0, z, η)) :
    EqOn γ (curve (index s) z η) (uIcc 0 T) :=
  eqOn_curve _ z η hγ (h0.trans (curve_zero hz s η).symm)

theorem increment_zero_of_eqOn (hz : z ∈ domain) (hq : 0 < Coordinates.sq z)
    (k : Fin 2) (δ : ℝ) {η a : Point}
    {ζ : Arc.Data → ℝ → Rotation.State} {τ : Arc.Data → ℝ}
    (hζ : EqOn (ζ (0, a, η)) (curve k z η) (uIcc 0 (time z))) (hτ : τ (0, a, η) = time z) :
    Arc.increment (1 / 2000) (frequencies k) (frequencies (other k)) δ ζ τ 0 a η =
      (phaseC z (time z) k * η.2,
        -phaseD z (time z) k * sin η.1 * cos η.1) := by
  rw [Arc.increment, hτ, ← integrated_zero_of_pos hz hq k η δ (time z)]
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (Arc.rate _ _ _ _ _) (hζ ht)

end Kirchhoff.Slow.PlanarArc
