module

public import Weights.OldModel
public import Weights.OldBound

@[expose] public section

/-!
# From the tame estimate to the old passive product

We keep both readings at a middle. The source parameter of step k+1
may differ from the target reading of step k. The error budget pays
for both the within-edge variation and this extra jump. Small passive
amplitudes enter through the bound σ ≤ v, with v the error scale.
-/

noncomputable section

namespace Kirchhoff.Weights.Old

open Cascade Cascade.Products Gevrey.Averaging
open Finset Real Period
open StageWeight (Waits Clock steps mark gen frequency short eps varrho)

variable {M C a R α U ω r κ : ℝ} {H : ℕ → ℝ} {extra : ℕ → ℕ}
variable {j k s t n l W K : ℕ}

/-- Raw readings along a finite path. The two parameter values attached
to the common node k+1 are arrive k and source (k+1). -/
structure Readings (Q : Type*) where
  arc : ℕ → Period
  guide : ℕ → Period
  source : ℕ → Q
  arrive : ℕ → Q
  deviation : ℕ → ℝ
  sigma : ℕ → ℝ

namespace Readings

variable {Q : Type*} [PseudoMetricSpace Q]

def variation (X : Readings Q) (k : ℕ) :=
  dist (X.source k) (X.arrive k) + dist (X.arrive k) (X.source (k+1))

def weight (X : Readings Q) (v : ℕ → ℝ) (k : ℕ) :=
  X.deviation k + v k + X.variation k

def data (X : Readings Q) (P : Reference Q) (C : ℝ) (v : ℕ → ℝ) : Data :=
  { arc := X.arc
    outOrbit := fun j k => P.outOrbit j (X.source k)
    inOrbit := fun j k => P.inOrbit j (X.source k)
    b := fun k => P.b (X.source k)
    e := fun k => 2*C^2*X.weight v k }

/-- The local coefficient version of Lemma 4.1 and exponential
convergence of the guide. No assumptions on any product or on either
long length occur here. -/
structure Local (X : Readings Q) (P : Reference Q) (L : Layout)
    (v : ℕ → ℝ) (C M r : ℝ) (n : ℕ) : Prop where
  actual : ∀ k < n, Valid M (X.arc k)
  nonneg : ∀ k < n, 0 ≤ X.deviation k
  small : ∀ k < n, X.sigma k ≤ v k
  track : ∀ k < n, Close (X.arc k) (X.guide k)
    (C * (X.deviation k + v k + X.sigma k))
  outgoing : ∀ j k, k < n → L.start j ≤ k → k < L.before j →
    Close (X.guide k) (P.outOrbit j (X.source k)) (C*r^(L.before j-k))
  incoming : ∀ j k, k < n → L.after j ≤ k → k < L.start (j+1) →
    Close (X.guide k) (P.inOrbit j (X.source k)) (C*r^(k-L.after j))

variable {X : Readings Q} {P : Reference Q} {L : Layout} {N : ℕ → ℕ} {v : ℕ → ℝ}

theorem variation_nonneg (X : Readings Q) (k : ℕ) : 0 ≤ X.variation k :=
  add_nonneg dist_nonneg dist_nonneg

theorem step_le (X : Readings Q) (k : ℕ) : dist (X.source (k+1)) (X.source k) ≤ X.variation k := by
  rw [dist_comm]
  exact dist_triangle _ (X.arrive k) _

theorem Local.weight_nonneg (h : X.Local P L v C M r n)
    (hw : ∀ j, 0 < v j) (hk : k < n) : 0 ≤ X.weight v k := by
  have hv := hw k
  exact add_nonneg (add_nonneg (h.nonneg k hk) hv.le) (X.variation_nonneg k)

theorem Local.error_nonneg (h : X.Local P L v C M r n)
    (hw : ∀ j, 0 < v j) (hk : k < n) : 0 ≤ (X.data P C v).e k :=
  mul_nonneg (by positivity : 0 ≤ 2*C^2) (h.weight_nonneg hw hk)

theorem Local.motion (h : X.Local P L v C M r n) (hw : ∀ j, 0 < v j)
    (hP : P.Regular C) (hC : 1 ≤ C) {b : ℝ} (hb : Admissible C b) (hk : k < n) :
    Close ((P.orbit (X.source (k+1))).readAt b)
      ((P.orbit (X.source k)).readAt b) ((X.data P C v).e k) := by
  have hv := hw k
  have hx : dist (X.source (k+1)) (X.source k) ≤ X.weight v k :=
    (X.step_le k).trans (le_add_of_nonneg_left (add_nonneg (h.nonneg k hk) hv.le))
  exact (hP.motion hC hb _ _).mono
    (mul_le_mul (by linarith only [show 0 ≤ C^2 by positivity] : C^2 ≤ 2*C^2)
      hx dist_nonneg (by positivity))

theorem Local.track_bound (h : X.Local P L v C M r n) (hw : ∀ j, 0 < v j)
    (hC : 1 ≤ C) (hk : k < n) :
    Close (X.arc k) (X.guide k) ((X.data P C v).e k) := by
  have hc := zero_le_one.trans hC
  have hx : X.deviation k + v k + X.sigma k ≤ 2*X.weight v k := by
    unfold weight
    linarith only [h.nonneg k hk, h.small k hk, X.variation_nonneg k]
  refine (h.track k hk).mono ?_
  calc
    _ ≤ C * (2*X.weight v k) := mul_le_mul_of_nonneg_left hx hc
    _ = 2*C * X.weight v k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith : 2*C ≤ 2*C^2) (h.weight_nonneg hw hk)

theorem Local.fits (h : X.Local P L v C M r n) (hw : ∀ j, 0 < v j)
    (hP : P.Regular C) (hC : 1 ≤ C) (hM : C^2 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (X.data P C v).Fits L M r 0 n := by
  have hcm : C ≤ M := le_trans (by nlinarith) hM
  have hm := (zero_le_one.trans hC).trans hcm
  refine ⟨fun k _ hk => h.actual k hk, fun _ _ hk => h.error_nonneg hw hk,
    fun j _ _ _ => Reference.regular_readAt (hP.valid _) hC (hP.out j) hM,
    fun j _ _ _ => Reference.regular_readAt (hP.valid _) hC (hP.inc j) hM,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun j _ _ hk => h.motion hw hP hC (hP.out j) hk,
    fun j _ _ hk => h.motion hw hP hC (hP.inc j) hk, ?_, ?_⟩
  · intro j k _ hk hs ht
    have hc := (h.track_bound hw hC hk).trans (h.outgoing j k hk hs ht)
    refine hc.mono ?_
    rw [add_comm]
    exact add_le_add (mul_le_mul hcm
      (pow_le_pow_of_le_one hr hr' (by omega)) (pow_nonneg hr _) hm) le_rfl
  · intro j k _ hk hs ht
    have hc := (h.track_bound hw hC hk).trans (h.incoming j k hk hs ht)
    refine hc.mono ?_
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right hcm (pow_nonneg hr _)) le_rfl

theorem error_sum (h : ∑ k ∈ range n, X.weight v k ≤ κ) (P : Reference Q)
    (hκ : 2*C^2*κ ≤ 1) : ∑ k ∈ range n, (X.data P C v).e k ≤ 1 := by
  dsimp only [data]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hκ

def oldRadius (a R : ℝ) (N : ℕ → ℕ) (k : ℕ) := varrho a R (gen N k)

/-- The contribution of the rounding errors is controlled by the shifted
waiting budget even when successive long waits have unbounded ratio. -/
theorem weight_sum (hc : Clock a R H N)
    (h : ∑ k ∈ range n, (X.deviation k + X.variation k) ≤ κ) :
    ∑ k ∈ range n, X.weight (oldRadius a R N) k ≤ κ + 24 * StageWeight.total a R H := by
  have he (k : ℕ) : X.weight (oldRadius a R N) k = (X.deviation k + X.variation k) +
      varrho a R (gen N k) := by unfold weight oldRadius; ring
  simp only [he, sum_add_distrib] at h ⊢
  exact add_le_add h (hc.sum_varrho _)

def transfer (X : Readings Q) (a R ω : ℝ) (N : ℕ → ℕ) (k : ℕ) :=
  (X.arc k).U (ω / frequency a R (gen N k))

/-- Far future for any subinterval of a finite tame path. Incoming and
outgoing parameters may differ at every marked node. -/
theorem Local.far (h : X.Local P (clockLayout a R H extra)
    (oldRadius a R (steps a R H extra)) C M r n)
    (hw : Waits a R H) (hW : (W:ℝ)+1 ≤ √R) (hx : ∀ m, extra m ≤ W)
    (hP : P.Regular C) (hC : 1 ≤ C) (hcm : C^2 ≤ M) (hM : Real.exp 1 ≤ M)
    (hr : 0 ≤ r) (hr' : r < 1) (hα : 0 < α)
    (hU : 0 ≤ U) (hω₀ : 0 < ω) (hω : ω ≤ U * frequency a R l)
    (hK : Wide M a U α r K) (hR : prefactor M ≤ Real.exp (α/32 * √R))
    (hmark : mark (steps a R H extra) (4*(l+K+1)) ≤ s) (hst : s ≤ t) (htn : t ≤ n)
    (htame : ∑ k ∈ range n, X.weight (oldRadius a R (steps a R H extra)) k ≤ κ)
    (hκ : 2*C^2*κ ≤ 1) :
    Controlled (eps a R α l ^ (-(1/4) : ℝ))
      (segment (X.transfer a R ω (steps a R H extra)) s (t-s)) := by
  let D := X.data P C (oldRadius a R (steps a R H extra))
  have hv (j : ℕ) : 0 < oldRadius a R (steps a R H extra) j :=
    inv_pos.mpr (hw.frequency_pos _)
  have hf := h.fits hv hP hC hcm hr hr'.le
  have hs := hf.restrict (Nat.zero_le s) htn
  have he := (D.sub_drift (fun _ hk => h.error_nonneg hv hk) hst htn).trans (error_sum htame P hκ)
  exact hs.far hw hW hx hM hr hr' hα hU hω₀ hω hK hR hmark hst he

end Readings

end Kirchhoff.Weights.Old
