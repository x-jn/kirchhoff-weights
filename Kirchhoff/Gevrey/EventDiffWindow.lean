module

public import Kirchhoff.Gevrey.EventDiff

@[expose] public section

/-!
# Comparison of transverse crossings in a fixed interval

We parametrize the segment between actual stopping times and the
corresponding ideal segment by the same parameter in [0,1]. This permits
a fixed transversality window for the ideal family. In particular, the
bounds require no smallness of the separation of the two ideal stops.
-/

noncomputable section

namespace Kirchhoff.Gevrey.EventDiff

open Set Kirchhoff.Cascade.ShortArcs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g df F G dF dG : ℝ → V} {l r s t S T m K ε δ D u : ℝ}
    {ℓ : V →L[ℝ] ℝ}

private def path (s t u : ℝ) := t + (s - t) * u

@[simp] private theorem path_zero (s t : ℝ) : path s t 0 = t := by simp [path]
@[simp] private theorem path_one (s t : ℝ) : path s t 1 = s := by simp [path]

private theorem path_mem (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (hu : u ∈ Icc (0 : ℝ) 1) : path s t u ∈ Icc l r := by
  convert (convex_Icc l r) hs ht hu.1 (sub_nonneg.mpr hu.2) (add_sub_cancel ..) using 1
  simp only [path, smul_eq_mul]
  ring

private theorem path_sub (hs : |s - S| ≤ δ) (ht : |t - T| ≤ δ) (hu : u ∈ Icc (0 : ℝ) 1) :
    |path s t u - path S T u| ≤ δ := by
  rw [abs_le] at hs ht ⊢
  simpa only [mem_Icc, show path s t u - path S T u = path (s-S) (t-T) u by unfold path; ring]
    using path_mem hs ht hu

private theorem path_deriv (hd : ∀ v, HasDerivAt f (df v) v) (s t u : ℝ) :
    HasDerivAt (f ∘ path s t) ((s-t) • df (path s t u)) u := by
  have hp : HasDerivAt (path s t) (s-t) u := by
    unfold path
    simpa only [mul_one] using (((hasDerivAt_id' u).const_mul (s-t)).const_add t)
  exact (hd _).scomp u hp

private theorem normal_increment (ℓ : V →L[ℝ] ℝ)
    (hd : ∀ u, HasDerivAt f (df u) u) :
    ∃ u ∈ Icc (0 : ℝ) 1, ℓ (df u) = ℓ (f 1 - f 0) := by
  have h (u) : HasDerivAt (ℓ ∘ f) (ℓ (df u)) u :=
    ℓ.hasFDerivAt.comp_hasDerivAt u (hd u)
  obtain ⟨u, hu, h'⟩ := exists_hasDerivAt_eq_slope (ℓ ∘ f) (ℓ ∘ df) zero_lt_one
    (HasDerivAt.continuousOn (fun s _ => h s)) (fun s _ => h s)
  exact ⟨u, Ioo_subset_Icc_self hu, by simpa using h'⟩

/-- A uniform lower bound for the ideal derivative gives the individual
time shift by comparison at the actual root. -/
theorem shift_bound (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m)
    (hs : s ∈ Icc l r) (hS : S ∈ Icc l r)
    (hz : ℓ (f s) = 0) (hZ : ℓ (F S) = 0) (hc : ‖f s - F s‖ ≤ ε)
    (hF : ∀ v, HasDerivAt F (dF v) v)
    (hv : ∀ v ∈ Icc l r, m ≤ ℓ (dF v)) :
    |s-S| ≤ ε / m := by
  obtain ⟨u,hu,he⟩ := normal_increment ℓ (path_deriv hF s S)
  have h := hv _ (path_mem hs hS hu)
  simp only [Function.comp_apply, path_one, path_zero, map_sub, hZ, sub_zero, map_smul,
    smul_eq_mul] at he
  have hb := (hℓ (f s - F s)).trans hc
  rw [map_sub, hz, zero_sub, abs_neg, ← he, abs_mul, abs_of_nonneg (hm.le.trans h)] at hb
  exact (le_div_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans hb)

private theorem sync_time (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m)
    (hz : ℓ (f s) = 0) (hz' : ℓ (g t) = 0)
    (hf : ∀ v, HasDerivAt f (df v) v)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, m/2 ≤ ℓ (df (path s t u)))
    (he : ‖f t - g t‖ ≤ K * D) : |s-t| ≤ timeFactor K m * D := by
  obtain ⟨u,hu,heq⟩ := normal_increment ℓ (path_deriv hf s t)
  have h := hv _ hu
  simp only [Function.comp_apply, path_one, path_zero, map_sub, hz, zero_sub, map_smul,
    smul_eq_mul] at heq
  have hb := (hℓ (f t - g t)).trans he
  rw [map_sub, hz', sub_zero, ← abs_neg, ← heq, abs_mul, abs_of_nonneg ((half_pos hm).le.trans h)] at hb
  rw [timeFactor, div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith only [(mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans hb]


private theorem sync_increment {z dz v : ℝ → V} {x A B C : ℝ}
    (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m)
    (hd : ∀ u, HasDerivAt z (dz u) u)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, m ≤ ℓ (v u))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖v u‖ ≤ K)
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, ‖dz u - x • v u‖ ≤ A)
    (hz : ℓ (z 1) = 0) (h₀ : ‖z 0‖ ≤ B) (hle : A+B ≤ C) :
    |x| ≤ C/m ∧ ‖z 1‖ ≤ C + C/m*K := by
  have hx : |x| ≤ C/m := by
    obtain ⟨u,hu,hu'⟩ := normal_increment ℓ hd
    have h := hv u hu
    have he : ℓ (dz u + z 0) = 0 := by rw [map_add, hu', map_sub, hz, sub_add_cancel]
    have ha := hℓ (dz u + z 0 - x • v u)
    rw [map_sub, he, zero_sub, abs_neg, map_smul, smul_eq_mul, abs_mul,
      abs_of_nonneg (hm.le.trans h)] at ha
    rw [add_sub_right_comm] at ha
    exact (le_div_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
      (ha.trans ((norm_add_le ..).trans ((add_le_add (hr u hu) h₀).trans hle))))
  have hdz (u) (hu : u ∈ Icc (0 : ℝ) 1) : ‖dz u‖ ≤ A + C/m*K := by
    have hv' : ‖x • v u‖ ≤ C/m*K := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hx (hb _ hu) (norm_nonneg _) ((abs_nonneg _).trans hx)
    exact (norm_le_norm_sub_add (dz u) (x • v u)).trans (add_le_add (hr u hu) hv')
  have h₁ := time_error hd hdz (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero, abs_one, mul_one] at h₁
  exact ⟨hx, (norm_le_norm_sub_add (z 1) (z 0)).trans ((add_le_add h₁ h₀).trans
    (by linarith only [hle]))⟩

/-- Compare two actual roots and two ideal roots. The ideal curve F needs
a positive normal speed only between the ideal roots. The curves f,F have
close velocities at times separated by at most the tolerance δ. -/
theorem sync_stopped {U : ℝ} (hℓ : ∀ z, |ℓ z| ≤ ‖z‖)
    (hm : 0 < m) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) (hS : S ∈ Icc 0 U) (hT : T ∈ Icc 0 U)
    (hSl : S ∈ Icc l r) (hTl : T ∈ Icc l r)
    (hfz : ℓ (f s) = 0) (hgz : ℓ (g t) = 0)
    (hFz : ℓ (F S) = 0) (hGz : ℓ (G T) = 0)
    (hf : ∀ u, HasDerivAt f (df u) u)
    (hF : ∀ u, HasDerivAt F (dF u) u)
    (hG : ∀ u, HasDerivAt G (dG u) u)
    (hv : ∀ u ∈ Icc l r, m ≤ ℓ (dF u))
    (hb : ∀ u ∈ Icc 0 U, ‖dF u‖ ≤ K)
    (hd : ∀ u ∈ Icc 0 U, ‖dF u - dG u‖ ≤ K * D)
    (hc : ‖f t - g t‖ ≤ K * D)
    (he : ‖f t - g t - (F t - G t)‖ ≤ ε * D)
    (hδ : δ ≤ ε) (hε : ε ≤ m/2) (hsS : |s-S| ≤ δ) (htT : |t-T| ≤ δ)
    (hvel : ∀ x ∈ Icc 0 U, ∀ y ∈ Icc 0 U, |x-y| ≤ δ → ‖df x - dF y‖ ≤ ε) :
    |s - t| ≤ timeFactor K m * D ∧
    |s - t - (S - T)| ≤ timeError K m * ε * D ∧
    ‖(f s - g t) - (F S - G T)‖ ≤ outputError K m * ε * D := by
  let v (u : ℝ) := dF (path S T u)
  have hε₀ := (abs_nonneg _).trans (htT.trans hδ)
  have hdiff (u) (hu : u ∈ Icc (0 : ℝ) 1) : ‖df (path s t u) - v u‖ ≤ ε :=
    hvel _ (path_mem hs ht hu) _ (path_mem hS hT hu) (path_sub hsS htT hu)
  have hv' (u) (hu : u ∈ Icc (0 : ℝ) 1) : m ≤ ℓ (v u) := hv _ (path_mem hSl hTl hu)
  have htime : |s-t| ≤ timeFactor K m * D := by
    refine sync_time hℓ hm hfz hgz hf ?_ hc
    intro u hu
    have h := (hℓ _).trans (hdiff u hu)
    rw [map_sub] at h
    linarith only [(abs_le.mp h).1,hv' u hu,hε]
  let z (u : ℝ) := (f (path s t u) - g t) - (F (path S T u) - G T)
  let dz (u : ℝ) := (s-t) • df (path s t u) - (S-T) • v u
  have hder (u : ℝ) : HasDerivAt z (dz u) u :=
    ((path_deriv hf s t u).sub_const (g t)).sub ((path_deriv hF S T u).sub_const (G T))
  have hz : ℓ (z 1) = 0 := by simp [z, hfz, hgz, hFz, hGz]
  have hdz (u) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖dz u - ((s-t)-(S-T)) • v u‖ ≤ timeFactor K m * D * ε := by
    dsimp only [dz]
    rw [sub_smul (s-t) (S-T), sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul htime (hdiff u hu) (norm_nonneg _) ((abs_nonneg _).trans htime)
  have hz₀ : ‖z 0‖ ≤ ε*D + K*D*ε := by
    have h := time_error (f := fun x => F x - G x) (g := fun x => dF x - dG x)
      (fun x => (hF x).sub (hG x)) hd hT ht
    simp only [z, path_zero]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F t - G t) _).trans
      (add_le_add he (h.trans (mul_le_mul_of_nonneg_left (htT.trans hδ) (mul_nonneg hK hD))))
  have hm' : timeFactor K m * D * ε + (ε*D + K*D*ε) ≤ linearFactor K m * ε * D := by
    unfold linearFactor
    linarith only [mul_nonneg (mul_nonneg (timeFactor_nonneg hK hm) hD) hε₀]
  obtain ⟨hτ,hstop⟩ := sync_increment hℓ hm hder hv'
    (fun u hu => hb _ (path_mem hS hT hu)) hdz hz hz₀ hm'
  refine ⟨htime,hτ.trans_eq (by unfold timeError; ring),?_⟩
  simp only [z, path_one] at hstop
  exact hstop.trans_eq (by unfold outputError timeError; ring)

#print axioms sync_stopped
#print axioms shift_bound

end Kirchhoff.Gevrey.EventDiff
