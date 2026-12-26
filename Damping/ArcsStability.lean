module

public import Damping.ArcsDamped
public import Damping.ArcsRates

@[expose] public section

/-!
# A finite collection of oscillators with a shared coefficient

The comparison for each oscillator is integrated against the size of
its initial pair. Consequently the feedback into the common coefficient
only costs one frequency moment of the *squared* amplitudes. The direct
input perturbations need no frequency weight here.

The coefficient can contain a separate, prescribed term. Taking the
whole support gives continuous dependence between two actual arcs.
Taking the active set gives the comparison with a frozen ideal arc.
-/

noncomputable section

namespace Damping.Arcs

open Set

variable {ι : Type*}

/-- A family of oscillators on one time window, including any zero
coordinates. The rule producing the common coefficient is kept separate. -/
structure Signals (I : Finset ι) (H T : ℝ) (ρ d : ι → ℝ) (c : ℝ → ℝ)
    (x v : ι → ℝ → ℝ) : Prop where
  control : Control H T c
  damp : ∀ i ∈ I, 0 ≤ d i
  solves : ∀ i ∈ I, Damped T (ρ i) (d i) c (x i) (v i)

def envelope (x v y w : ι → ℝ → ℝ) (i : ι) :=
  amp (x i 0) (v i 0) + amp (y i 0) (w i 0)

def deviation (x v y w : ι → ℝ → ℝ) (i : ι) :=
  amp (x i 0 - y i 0) (v i 0 - w i 0)

/-- Initial differences plus the integrated residual from frequency
and damping changes. -/
def residual (H T ρ η d e P : ℝ) :=
  (|ρ - η| * H + 2 * |d - e|) * (factor H T * P) * T

def feedback (H T M : ℝ) :=
  1 + factor H T ^ 3 * M * Real.exp ((factor H T ^ 3 * M + 1) * T)

variable {I B : Finset ι} {H T E A M t ρ₀ η₀ d₀ e₀ P₀ : ℝ}
  {ρ η d e P U : ι → ℝ} {c b G : ℝ → ℝ} {x v y w : ι → ℝ → ℝ}

theorem IsArc.signals {β : ℝ} (h : IsArc I β ρ d x v (Icc 0 T))
    (hB : B ⊆ I) (hd : ∀ i ∈ B, 0 ≤ d i)
    (hc : Control H T (stiffness I β x)) :
    Signals B H T ρ d (stiffness I β x) x v :=
  ⟨hc, hd, fun i hi u hu => h u hu i (hB hi)⟩

theorem Signals.subset (h : Signals I H T ρ d c x v) (hB : B ⊆ I) :
    Signals B H T ρ d c x v :=
  ⟨h.control, fun i hi => h.damp i (hB hi), fun i hi => h.solves i (hB hi)⟩

theorem Signals.amp_le {i : ι} (h : Signals I H T ρ d c x v)
    (hi : i ∈ I) (ht : t ∈ Icc 0 T) :
    amp (x i t) (v i t) ≤ factor H T * amp (x i 0) (v i 0) :=
  h.control.damped (h.damp i hi) (h.solves i hi) ht

theorem envelope_nonneg (x v y w : ι → ℝ → ℝ) (i : ι) :
    0 ≤ envelope x v y w i :=
  add_nonneg (amp_nonneg _ _) (amp_nonneg _ _)

theorem deviation_nonneg (x v y w : ι → ℝ → ℝ) (i : ι) :
    0 ≤ deviation x v y w i := amp_nonneg _ _

theorem Signals.envelope_le {i : ι} (h : Signals I H T ρ d c x v)
    (h' : Signals I H T η e b y w) (hi : i ∈ I) (ht : t ∈ Icc 0 T) :
    amp (x i t) (v i t) + amp (y i t) (w i t) ≤ factor H T * envelope x v y w i := by
  rw [envelope, mul_add]
  exact add_le_add (h.amp_le hi ht) (h'.amp_le hi ht)

theorem residual_zero (H T ρ d P : ℝ) : residual H T ρ ρ d d P = 0 := by
  simp [residual]

theorem feedback_ge_one (hH : 0 ≤ H) (hM : 0 ≤ M) (T : ℝ) : 1 ≤ feedback H T M := by
  have := factor_nonneg hH T
  exact le_add_of_nonneg_right (by positivity)

theorem Control.integrated {X V Y W : ℝ → ℝ}
    (hc : Control H T c) (hb : Control H T b) (hd : 0 ≤ d₀) (he : 0 ≤ e₀)
    (h : Damped T ρ₀ d₀ c X V) (h' : Damped T η₀ e₀ b Y W)
    (hP : amp (Y 0) (W 0) ≤ P₀)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt G |c u - b u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) :
    amp (X t - Y t) (V t - W t) ≤ factor H T *
      (amp (X 0 - Y 0) (V 0 - W 0) + residual H T ρ₀ η₀ d₀ e₀ P₀ +
        |ρ₀| * (factor H T * P₀) * G t) := by
  let R := |ρ₀ - η₀| * H + 2 * |d₀ - e₀|
  let F := fun u => |ρ₀| * G u + R * u
  let q := fun u => |ρ₀| * |c u - b u| + R
  have hH := hc.pos.le
  have hR : 0 ≤ R := by unfold R; positivity
  have hA := factor_nonneg hH T
  have hB := mul_nonneg hA ((amp_nonneg _ _).trans hP)
  have hF₀ : F 0 = 0 := by simp [F, hG₀]
  have hF : MonotoneOn F (Icc 0 T) := by
    intro u hu v hv huv
    exact add_le_add (mul_le_mul_of_nonneg_left (hG hu hv huv) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left huv hR)
  have hq (u) (hu : u ∈ Icc 0 T) : HasDerivWithinAt F (q u) (Icc 0 T) u := by
    exact (((hr u hu).const_mul |ρ₀|).add
      ((hasDerivWithinAt_id u (Icc 0 T)).const_mul R)).congr_deriv (by simp [q])
  have hs := hc.forced (t := t) (r := q) (G := F) hd (h.sub h') hB hF₀ hF hq
  refine le_trans (hs ?_ ht) (mul_le_mul_of_nonneg_left ?_ hA)
  · intro u hu
    simp only [q, R, mul_comm (factor H T * P₀), ← add_assoc]
    exact difference_source hc.one (hb.abs hu) le_rfl
      ((hb.damped he h' hu).trans (mul_le_mul_of_nonneg_left hP hA)) _ _ _ _
  · have ht' := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hR hB)
    unfold F
    change _ ≤ _ + R * (factor H T * P₀) * T + _
    linarith only [ht']

theorem Signals.integrated {i : ι} (h : Signals I H T ρ d c x v)
    (h' : Signals I H T η e b y w) (hi : i ∈ I)
    (hP : envelope x v y w i ≤ P i)
    (hU : deviation x v y w i + residual H T (ρ i) (η i) (d i) (e i) (P i) ≤ U i)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt G |c u - b u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) :
    amp (x i t - y i t) (v i t - w i t) ≤ factor H T *
      (U i + |ρ i| * (factor H T * P i) * G t) := by
  have hP' : amp (y i 0) (w i 0) ≤ P i :=
    (le_add_of_nonneg_left (amp_nonneg _ _)).trans hP
  exact (h.control.integrated h'.control (h.damp i hi) (h'.damp i hi)
    (h.solves i hi) (h'.solves i hi) hP' hG₀ hG hr ht).trans
    (mul_le_mul_of_nonneg_left (add_le_add hU le_rfl)
      (factor_nonneg h.control.pos.le T))

theorem phase_sq_sub {X V Y W A B : ℝ}
    (hA : amp X V + amp Y W ≤ A) (hB : amp (X-Y) (V-W) ≤ B) :
    |X ^ 2 - Y ^ 2| ≤ A * B ∧ |V ^ 2 - W ^ 2| ≤ A * B := by
  have hA₀ := (add_nonneg (amp_nonneg X V) (amp_nonneg Y W)).trans hA
  rw [sq_sub_sq, sq_sub_sq, abs_mul, abs_mul]
  exact ⟨mul_le_mul ((abs_add_le _ _).trans
      ((add_le_add (le_amp_fst _ _) (le_amp_fst _ _)).trans hA))
      ((le_amp_fst _ _).trans hB) (abs_nonneg _) hA₀,
    mul_le_mul ((abs_add_le _ _).trans
      ((add_le_add (le_amp_snd _ _) (le_amp_snd _ _)).trans hA))
      ((le_amp_snd _ _).trans hB) (abs_nonneg _) hA₀⟩


theorem Signals.mass_integrated (h : Signals I H T ρ d c x v)
    (h' : Signals I H T η e b y w)
    (hP : ∀ i ∈ I, envelope x v y w i ≤ P i)
    (hU : ∀ i ∈ I, deviation x v y w i +
      residual H T (ρ i) (η i) (d i) (e i) (P i) ≤ U i)
    (hG₀ : G 0 = 0) (hG : MonotoneOn G (Icc 0 T))
    (hr : ∀ u ∈ Icc 0 T, HasDerivWithinAt G |c u - b u| (Icc 0 T) u)
    (ht : t ∈ Icc 0 T) :
    |mass I x t - mass I y t| ≤
      factor H T ^ 2 * (∑ i ∈ I, P i * U i) +
      factor H T ^ 3 * (∑ i ∈ I, |ρ i| * P i ^ 2) * G t := by
  unfold mass
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hA := (h.envelope_le h' hi ht).trans
    (mul_le_mul_of_nonneg_left (hP i hi) (factor_nonneg h.control.pos.le T))
  have hB := h.integrated (P := P) (U := U) h' hi (hP i hi) (hU i hi) hG₀ hG hr ht
  exact (phase_sq_sub hA hB).1.trans_eq (by ring)

/-- A single scalar integral closes the coefficient comparison. -/
theorem Signals.stable (h : Signals I H T ρ d c x v)
    (h' : Signals I H T η e b y w)
    (hP : ∀ i ∈ I, envelope x v y w i ≤ P i)
    (hU : ∀ i ∈ I, deviation x v y w i +
      residual H T (ρ i) (η i) (d i) (e i) (P i) ≤ U i)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (ha : (∑ i ∈ I, P i * U i) ≤ A)
    (hm : (∑ i ∈ I, |ρ i| * P i ^ 2) ≤ M)
    (hclose : ∀ u ∈ Icc 0 T, |c u - b u| ≤ E + |mass I x u - mass I y u|)
    (ht : t ∈ Icc 0 T) :
    |c t - b t| ≤ feedback H T M * (E + factor H T ^ 2 * A) := by
  have hT := h.control.time
  have hF := factor_nonneg h.control.pos.le T
  have hcont : ContinuousOn (fun u => |c u - b u|) (Icc 0 T) :=
    (h.control.continuousOn.sub h'.control.continuousOn).abs
  obtain ⟨G, hG₀, hG, hr⟩ := exists_monotone_primitive hT hcont (fun _ _ => abs_nonneg _)
  have hg (u) (hu : u ∈ Icc 0 T) : 0 ≤ G u :=
    hG₀.symm.trans_le (hG (left_mem_Icc.mpr hT) hu hu.1)
  have hQ (u) (hu : u ∈ Icc 0 T) :
      |c u - b u| ≤ factor H T ^ 3 * M * G u + (E + factor H T ^ 2 * A) := by
    refine (hclose u hu).trans ((add_le_add (le_refl E)
      (h.mass_integrated h' hP hU hG₀ hG hr hu)).trans ?_)
    exact (add_le_add (le_refl E) (add_le_add
      (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
        (by positivity : 0 ≤ factor H T ^ 3)) (hg u hu)))).trans_eq (by ring)
  have hC : 0 ≤ factor H T ^ 3 * M := by positivity
  have hgr := affine_growth_bound hr hG₀ hg hC (by positivity) hQ ht
  exact (hQ t ht).trans ((add_le_add (mul_le_mul_of_nonneg_left hgr hC)
    le_rfl).trans_eq (by unfold feedback; ring))

end Damping.Arcs
