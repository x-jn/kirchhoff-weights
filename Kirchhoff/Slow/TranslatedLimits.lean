module

public import Kirchhoff.Slow.EndpointInverse
public import Kirchhoff.Slow.Persistence
public import Kirchhoff.Slow.TailSchedule

@[expose] public section

noncomputable section

open Filter Topology BoundedContinuousFunction Metric Function

namespace Kirchhoff.Slow

/-!
# Geometric convergence near repeated tails

The full period return is only differentiated at its fixed point. Its
bilateral linear inverse is used after extending the deviation by zero
outside the tail. Finite residue classes then recover statements at all
elementary times.
-/

section FixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {p : E} {x : ℤ → E} {K : ℝ} {l : Filter ℤ}

private theorem small_row (hx : Tendsto x l (𝓝 p))
    (hR : ∀ᶠ n in l, x (n+1) = F (x n))
    (hp : F p = p) (hF : DifferentiableAt ℝ F p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ‖x n - p‖ ≤ 1 ∧
      ‖x (n+1) - p - fderiv ℝ F p (x n - p)‖ ≤ δ * ‖x n - p‖ := by
  have h := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO.mp hF.hasFDerivAt) hδ
  filter_upwards [hR,hx.eventually h,hx.eventually (ball_mem_nhds p (zero_lt_one : (0 : ℝ) < 1))] with n h₁ h₂ h₃
  rw [h₁]
  refine ⟨by rw [← dist_eq_norm]; exact (mem_ball.mp h₃).le, ?_⟩
  simpa only [hp] using h₂

private theorem fixed_inverse
    (hi : Bilateral.HasInverse (fun _ => fderiv ℝ F p) (fun _ => 1) K) :
    ∃ G : (ℤ →ᵇ E) ≃L[ℝ] (ℤ →ᵇ E),
      ∀ (b : ℤ →ᵇ E) (k : ℤ), G b (k+1) = fderiv ℝ F p (G b k) + b (k+1) := by
  obtain ⟨G,_,_,hG,_⟩ := hi.equiv (C := ‖fderiv ℝ F p‖) (fun _ => le_rfl)
  exact ⟨G,hG⟩


/-- Convergence toward a nondegenerate fixed point on the right tail
is exponential whenever the constant linear recurrence is invertible. -/
theorem right_decay_of_inverse
    (hi : Bilateral.HasInverse (fun _ => fderiv ℝ F p) (fun _ => 1) K)
    (hx : Tendsto x atTop (𝓝 p))
    (hR : ∀ᶠ n in atTop, x (n+1) = F (x n))
    (hp : F p = p) (hF : DifferentiableAt ℝ F p) :
    ∃ k : ℤ, ∃ r > 0, ∃ C ≥ 0, ∀ n : ℤ, k ≤ n →
      ‖x n - p‖ ≤ C * Real.exp (-r * ((n:ℝ)-k)) := by
  obtain ⟨G,hG⟩ := fixed_inverse hi
  obtain ⟨δ,hδ,r,hr,D,hD,h⟩ := Persistence.decay_tails
    (A := fun _ => fderiv ℝ F p) hG
  obtain ⟨k,hk⟩ := eventually_atTop.mp (small_row hx hR hp hF hδ)
  let z : ℤ →ᵇ E := ofNormedAddCommGroupDiscrete
    (fun i => if k ≤ i then x i - p else 0) 1 fun i => by
      split
      · exact (hk i (by assumption)).1
      · simp
  have he (i : ℤ) (right : k ≤ i) : z i = x i - p := ite_eq_left right
  refine ⟨k,r,hr,D*‖z‖,by positivity,?_⟩
  intro n hn
  rw [← he n hn]
  apply (h k z).1 _ n hn
  intro i hi
  rw [he (i+1) (by omega),he i (by omega)]
  exact (hk i hi).2


/-- Convergence toward a nondegenerate fixed point on the left tail
is exponential whenever the constant linear recurrence is invertible. -/
theorem left_decay_of_inverse
    (hi : Bilateral.HasInverse (fun _ => fderiv ℝ F p) (fun _ => 1) K)
    (hx : Tendsto x atBot (𝓝 p))
    (hR : ∀ᶠ n in atBot, x (n+1) = F (x n))
    (hp : F p = p) (hF : DifferentiableAt ℝ F p) :
    ∃ k : ℤ, ∃ r > 0, ∃ C ≥ 0, ∀ n : ℤ, n ≤ k →
      ‖x n - p‖ ≤ C * Real.exp (-r * ((k:ℝ)-n)) := by
  obtain ⟨G,hG⟩ := fixed_inverse hi
  obtain ⟨δ,hδ,r,hr,D,hD,h⟩ := Persistence.decay_tails
    (A := fun _ => fderiv ℝ F p) hG
  obtain ⟨k,hk⟩ := eventually_atBot.mp (small_row hx hR hp hF hδ)
  let z : ℤ →ᵇ E := ofNormedAddCommGroupDiscrete
    (fun i => if i ≤ k then x i - p else 0) 1 fun i => by
      split
      · exact (hk i (by assumption)).1
      · simp
  have he (i : ℤ) (left : i ≤ k) : z i = x i - p := ite_eq_left left
  refine ⟨k,r,hr,D*‖z‖,by positivity,?_⟩
  intro n hn
  rw [← he n hn]
  apply (h k z).2 _ n hn
  intro i hi
  rw [he (i+1) (by omega),he i (by omega)]
  exact (hk i hi.le).2

end FixedPoint

namespace Endpoint.Split

variable {F : Phase → Phase} {p : Phase} {x : ℤ → Phase}

theorem right_decay (hs : Split (fderiv ℝ F p))
    (hx : Tendsto x atTop (𝓝 p))
    (hR : ∀ᶠ n in atTop, x (n+1) = F (x n))
    (hp : F p = p) (hF : DifferentiableAt ℝ F p) :
    ∃ k : ℤ, ∃ r > 0, ∃ C ≥ 0, ∀ n : ℤ, k ≤ n →
      ‖x n - p‖ ≤ C * Real.exp (-r * ((n:ℝ)-k)) := by
  obtain ⟨_,_,hi⟩ := hs.constant_hasInverse
  exact right_decay_of_inverse hi hx hR hp hF


theorem left_decay (hs : Split (fderiv ℝ F p))
    (hx : Tendsto x atBot (𝓝 p))
    (hR : ∀ᶠ n in atBot, x (n+1) = F (x n))
    (hp : F p = p) (hF : DifferentiableAt ℝ F p) :
    ∃ k : ℤ, ∃ r > 0, ∃ C ≥ 0, ∀ n : ℤ, n ≤ k →
      ‖x n - p‖ ≤ C * Real.exp (-r * ((k:ℝ)-n)) := by
  obtain ⟨_,_,hi⟩ := hs.constant_hasInverse
  exact left_decay_of_inverse hi hx hR hp hF

end Endpoint.Split


namespace Translated

variable {E : Type*} [NormedAddCommGroup E]
  {x y : ℤ → E} {a P : ℤ} {ρ : ℤ → ℤ} {l : Filter ℤ}

omit [NormedAddCommGroup E] in
private theorem label (hy : Periodic y P) (n : ℤ) :
    y ((n-a)%P) = y (n-a) := by
  have h := hy.int_mul ((n-a)/P) ((n-a)%P)
  simpa only [Int.cast_id, Int.emod_add_ediv_mul] using h.symm

/-- From convergence of every translated coordinate to convergence at every
hit. The origin of the limiting periodic sequence is shifted by `a`. -/
theorem all_hits (hP : 0 < P) (hy : Periodic y P)
    (hdiv : Tendsto (fun n : ℤ => (n-a)/P) l l)
    (hρ : ∀ᶠ n in l, ρ n = a + n * P)
    (ht : ∀ i : ℤ, Tendsto (fun n => x (ρ n + i)) l (𝓝 (y i))) :
    Tendsto (fun n => x n - y (n-a)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : ∀ᶠ m in l, ∀ i ∈ Set.Ico (0:ℤ) P, dist (x (ρ m + i)) (y i) < ε :=
    (eventually_all_finite (Set.finite_Ico _ _)).mpr fun i _ =>
      Metric.tendsto_nhds.mp (ht i) ε hε
  filter_upwards [hdiv.eventually (hρ.and h)] with n hn
  have hrest : (n-a)%P ∈ Set.Ico (0:ℤ) P :=
    ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  have hh := hn.2 _ hrest
  have heq : ρ ((n-a)/P) + (n-a)%P = n := by
    rw [hn.1]
    have := Int.emod_add_ediv_mul (n-a) P
    omega
  rw [heq, label hy,dist_eq_norm] at hh
  rw [dist_zero_right]
  exact hh


omit [NormedAddCommGroup E] in
theorem right_ediv (a : ℤ) (hP : 0 < P) :
    Tendsto (fun n : ℤ => (n-a)/P) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (a+b*P)] with n hn
  rw [Int.le_ediv_iff_mul_le hP]
  omega

theorem right_all_hits (hP : 0 < P) (hy : Periodic y P)
    (hρ : ∀ᶠ n in atTop, ρ n = a + n * P)
    (ht : ∀ i : ℤ, Tendsto (fun n => x (ρ n + i)) atTop (𝓝 (y i))) :
    Tendsto (fun n => x n - y (n-a)) atTop (𝓝 0) :=
  all_hits hP hy (right_ediv _ hP) hρ ht


omit [NormedAddCommGroup E] in
theorem left_ediv (a : ℤ) (hP : 0 < P) :
    Tendsto (fun n : ℤ => (n-a)/P) atBot atBot := by
  rw [Filter.tendsto_atBot]
  intro b
  filter_upwards [eventually_le_atBot (a+b*P)] with n hn
  rw [Int.ediv_le_iff_le_mul hP]
  omega

theorem left_all_hits (hP : 0 < P) (hy : Periodic y P)
    (hρ : ∀ᶠ n in atBot, ρ n = a + n * P)
    (ht : ∀ i : ℤ, Tendsto (fun n => x (ρ n + i)) atBot (𝓝 (y i))) :
    Tendsto (fun n => x n - y (n-a)) atBot (𝓝 0) :=
  all_hits hP hy (left_ediv _ hP) hρ ht


/-- Arithmetic comparison of rates in periods and rates in elementary hits. -/
private theorem exponential_scale {r : ℝ} (hr : 0 < r) (hP : 0 < P) (t : ℤ) :
    Real.exp (-r * |((t/P:ℤ):ℝ)|) ≤ Real.exp r * Real.exp (-(r/P) * |(t:ℝ)|) := by
  let m := t / P
  let i := t % P
  have him : i + m * P = t := Int.emod_add_ediv_mul t P
  have hi : 0 ≤ i := Int.emod_nonneg _ hP.ne'
  have hi' : i < P := Int.emod_lt_of_pos _ hP
  have hR : (0:ℝ) < P := by exact_mod_cast hP
  have hI : (0:ℝ) ≤ i := by exact_mod_cast hi
  have hI' : (i:ℝ) < P := by exact_mod_cast hi'
  have heq : (i:ℝ) + m * (P:ℝ) = t := by exact_mod_cast him
  have hb : |(t:ℝ)| ≤ (1 + |(m:ℝ)|) * (P:ℝ) := by
    rw [← heq, add_mul, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hI,abs_of_pos hR]
    exact add_le_add hI'.le le_rfl
  have ha : |(t:ℝ)| / P ≤ 1 + |(m:ℝ)| := (div_le_iff₀ hR).mpr hb
  rw [← Real.exp_add, Real.exp_le_exp]
  change -r * |(m:ℝ)| ≤ _
  rw [neg_mul (r/P),div_mul_eq_mul_div, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left ha hr.le]


/-- Finite offsets do not alter the exponential rate except for the conversion
from periods to elementary hits. -/
theorem rate_all_hits (hP : 0 < P) (hy : Periodic y P)
    (hdiv : Tendsto (fun n : ℤ => (n-a)/P) l l)
    (hρ : ∀ᶠ n in l, ρ n = a + n * P)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ i ∈ Set.Ico (0:ℤ) P, ∀ᶠ m in l,
      ‖x (ρ m + i) - y i‖ ≤ C * Real.exp (-r * |(m:ℝ)|)) :
    ∀ᶠ n in l, ‖x n - y (n-a)‖ ≤ C * Real.exp r *
      Real.exp (-(r/P) * |(n:ℝ)-a|) := by
  have hu : ∀ᶠ m in l, ∀ i ∈ Set.Ico (0:ℤ) P,
      ‖x (ρ m + i) - y i‖ ≤ C * Real.exp (-r * |(m:ℝ)|) :=
    (eventually_all_finite (Set.finite_Ico _ _)).mpr h
  filter_upwards [hdiv.eventually (hρ.and hu)] with n hn
  have hrest : (n-a)%P ∈ Set.Ico (0:ℤ) P :=
    ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  have hh := hn.2 _ hrest
  have heq : ρ ((n-a)/P) + (n-a)%P = n := by
    rw [hn.1]
    have := Int.emod_add_ediv_mul (n-a) P
    omega
  rw [heq, label hy] at hh
  rw [mul_assoc, ← Int.cast_sub]
  exact hh.trans (mul_le_mul_of_nonneg_left (exponential_scale hr hP (n-a)) hC)


variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℝ E]
  {z : ℤ → B} {p : B} {J : ℤ → B → E}

/-- A finite list of differentiable prefix maps propagates the decay of
the block starts to that of all elementary returns. Only differentiability
at the limiting block start is used. -/
theorem rate_from_prefix (hP : 0 < P) (hy : Periodic y P)
    (hdiv : Tendsto (fun n : ℤ => (n-a)/P) l l)
    (hρ : ∀ᶠ n in l, ρ n = a + n * P)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hz : Tendsto z l (𝓝 p))
    (h : ∀ᶠ m in l, ‖z m - p‖ ≤ C * Real.exp (-r * |(m:ℝ)|))
    (hJ : ∀ i ∈ Set.Ico (0:ℤ) P, DifferentiableAt ℝ (J i) p ∧ J i p = y i ∧
      ∀ᶠ m in l, x (ρ m + i) = J i (z m)) :
    ∃ D ≥ 0, ∀ᶠ n in l, ‖x n - y (n-a)‖ ≤ D * Real.exp (-(r/P) * |(n:ℝ)-a|) := by
  obtain ⟨L,hL⟩ := ((Set.finite_Ico (0:ℤ) P).image
    (fun i => ‖fderiv ℝ (J i) p‖)).bddAbove
  have hle (i : ℤ) (hi : i ∈ Set.Ico (0:ℤ) P) : ‖fderiv ℝ (J i) p‖ ≤ L :=
    hL (Set.mem_image_of_mem _ hi)
  have hL0 : 0 ≤ L := (norm_nonneg (fderiv ℝ (J 0) p)).trans (hle 0 ⟨le_rfl,hP⟩)
  have hL1 : 0 ≤ 1+L := by positivity
  refine ⟨(1+L) * C * Real.exp r,by positivity,
    rate_all_hits hP hy hdiv hρ hr (mul_nonneg hL1 hC) ?_⟩
  intro i hi
  obtain ⟨hd,he,heq⟩ := hJ i hi
  have hlocal := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt) (zero_lt_one : (0:ℝ)<1)
  filter_upwards [h,heq,hz.eventually hlocal] with m hm hh hl
  rw [hh,← he]
  calc
    ‖J i (z m) - J i p‖ ≤ ‖J i (z m) - J i p - fderiv ℝ (J i) p (z m-p)‖ +
        ‖fderiv ℝ (J i) p (z m-p)‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 * ‖z m-p‖ + L * ‖z m-p‖ :=
      add_le_add hl (((fderiv ℝ (J i) p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hle i hi) (norm_nonneg _)))
    _ = (1 + L) * ‖z m-p‖ := (add_mul _ _ _).symm
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hL1


/-- The first m elementary maps in the displayed order. -/
def prefixMap (M : ℤ → E → E) : ℕ → E → E
  | 0 => id
  | m+1 => M m ∘ prefixMap M m

variable {M : ℤ → E → E} {N : ℕ}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem prefix_eq (he : ∀ i : ℤ, y (i+1) = M i (y i)) (m : ℕ) :
    prefixMap M m (y 0) = y m := by
  induction m with
  | zero => simp [prefixMap]
  | succ m ih => rw [prefixMap, comp_apply, ih, Nat.cast_succ, ← he]

theorem prefix_diff (he : ∀ i : ℤ, y (i+1) = M i (y i))
    (hd : ∀ i : ℤ, DifferentiableAt ℝ (M i) (y i)) (m : ℕ) :
    DifferentiableAt ℝ (prefixMap M m) (y 0) := by
  induction m with
  | zero => exact differentiableAt_id
  | succ m ih =>
    rw [prefixMap]
    exact DifferentiableAt.comp _ (by rw [prefix_eq he]; exact hd _) ih

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem prefix_eventually
    (hx : ∀ i : ℤ, ∀ᶠ m in l, x (ρ m + (i+1)) = M i (x (ρ m + i))) (j : ℕ) :
    ∀ᶠ m in l, x (ρ m + j) = prefixMap M j (x (ρ m)) := by
  induction j with
  | zero => exact Eventually.of_forall fun m => by simp [prefixMap]
  | succ j ih =>
    filter_upwards [ih,hx j] with m hm h
    rw [Nat.cast_succ,h,hm,prefixMap,comp_apply]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem period_recurrence
    (hρ : ∀ᶠ n in l, ρ n = a + n * N)
    (hshift : Tendsto (fun n : ℤ => n+1) l l)
    (hx : ∀ i : ℤ, ∀ᶠ m in l, x (ρ m + (i+1)) = M i (x (ρ m + i))) :
    ∀ᶠ m in l, x (ρ (m+1)) = prefixMap M N (x (ρ m)) := by
  filter_upwards [hρ, hshift.eventually hρ, prefix_eventually hx N] with m hm hn he
  have heq : ρ (m+1) = ρ m + N := by rw [hn,hm]; ring
  rwa [heq]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem period_fixed (hy : Periodic y (N:ℤ))
    (he : ∀ i : ℤ, y (i+1) = M i (y i)) :
    prefixMap M N (y 0) = y 0 := by
  rw [prefix_eq he]
  simpa using hy 0


/-- From a geometric estimate on a sequence sampled once per period to
uniform geometric estimates at each hit in the period. -/
theorem rate_of_sample (hN : 0 < N) (hy : Periodic y (N:ℤ))
    (hd : ∀ i : ℤ, DifferentiableAt ℝ (M i) (y i))
    (he : ∀ i : ℤ, y (i+1) = M i (y i))
    (hdiv : Tendsto (fun n : ℤ => (n-a)/(N:ℤ)) l l)
    (hρ : ∀ᶠ n in l, ρ n = a + n * N)
    (hx : ∀ i : ℤ, ∀ᶠ m in l, x (ρ m + (i+1)) = M i (x (ρ m + i)))
    (hz : Tendsto (fun n => x (ρ n)) l (𝓝 (y 0)))
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ᶠ m in l, ‖x (ρ m) - y 0‖ ≤ C * Real.exp (-r * |(m:ℝ)|)) :
    ∃ D ≥ 0, ∀ᶠ n in l, ‖x n - y (n-a)‖ ≤ D * Real.exp (-(r/N) * |(n:ℝ)-a|) := by
  have hP : (0 : ℤ) < N := by exact_mod_cast hN
  have hmap : ∀ i ∈ Set.Ico (0:ℤ) N, DifferentiableAt ℝ (prefixMap M i.toNat) (y 0) ∧
      prefixMap M i.toNat (y 0) = y i ∧
      ∀ᶠ m in l, x (ρ m + i) = prefixMap M i.toNat (x (ρ m)) := by
    intro i hi
    refine ⟨prefix_diff he hd _, ?_, ?_⟩
    · rw [prefix_eq he,Int.toNat_of_nonneg hi.1]
    · simpa only [Int.toNat_of_nonneg hi.1] using prefix_eventually hx i.toNat
  simpa only [Int.cast_natCast] using rate_from_prefix (J := fun i => prefixMap M i.toNat)
    hP hy hdiv hρ hr hC hz h hmap


end Translated

namespace Endpoint

open Translated

variable {M : ℤ → Phase → Phase} {x y : ℤ → Phase}
  {a : ℤ} {N : ℕ} {ρ : ℤ → ℤ}

/-- The derivative used in the periodic splitting test is the derivative
of the full composition of elementary maps. -/
theorem prefix_derivative (he : ∀ i : ℤ, y (i+1) = M i (y i))
    (hd : ∀ i : ℤ, DifferentiableAt ℝ (M i) (y i)) (m : ℕ) :
    fderiv ℝ (prefixMap M m) (y 0) =
      product (fun i => fderiv ℝ (M i) (y i)) m := by
  induction m with
  | zero =>
    rw [prefixMap,product]
    exact (hasFDerivAt_id _).fderiv
  | succ m ih =>
    rw [prefixMap,product,fderiv_comp _ (by rw [prefix_eq he]; exact hd _) (prefix_diff he hd m),
      prefix_eq he,ih]

namespace Split


/-- Once the full period is split, convergence at its starting marks
controls the entire right tail, including the interior of every period. -/
theorem right_periodic
    (hs : Split (product (fun i => fderiv ℝ (M i) (y i)) N))
    (hN : 0 < N) (hy : Periodic y (N:ℤ))
    (hd : ∀ i : ℤ, DifferentiableAt ℝ (M i) (y i))
    (he : ∀ i : ℤ, y (i+1) = M i (y i))
    (hρ : ∀ᶠ n in atTop, ρ n = a + n * N)
    (hx : ∀ i : ℤ, ∀ᶠ m in atTop, x (ρ m + (i+1)) = M i (x (ρ m + i)))
    (hz : Tendsto (fun n => x (ρ n)) atTop (𝓝 (y 0))) :
    ∃ s > 0, ∃ D ≥ 0, ∀ᶠ n in atTop,
      ‖x n - y (n-a)‖ ≤ D * Real.exp (-s * |(n:ℝ)-a|) := by
  rw [← prefix_derivative he hd] at hs
  have hshift : Tendsto (fun n : ℤ => n+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_id
  obtain ⟨k,r,hr,C,hC,h⟩ := hs.right_decay hz
    (period_recurrence hρ hshift hx) (period_fixed hy he) (prefix_diff he hd N)
  have hP : (0:ℤ) < N := by exact_mod_cast hN
  refine ⟨r / N, by positivity, rate_of_sample hN hy hd he (right_ediv _ hP) hρ hx hz hr
    (C := C * Real.exp (r * k)) (by positivity) ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (0:ℤ)] with n hn h0
  apply (h n hn).trans_eq
  rw [mul_assoc,← Real.exp_add,abs_of_nonneg (by exact_mod_cast h0 : (0:ℝ) ≤ n)]
  congr 2
  ring


/-- Once the full period is split, convergence at its starting marks
controls the entire left tail, including the interior of every period. -/
theorem left_periodic
    (hs : Split (product (fun i => fderiv ℝ (M i) (y i)) N))
    (hN : 0 < N) (hy : Periodic y (N:ℤ))
    (hd : ∀ i : ℤ, DifferentiableAt ℝ (M i) (y i))
    (he : ∀ i : ℤ, y (i+1) = M i (y i))
    (hρ : ∀ᶠ n in atBot, ρ n = a + n * N)
    (hx : ∀ i : ℤ, ∀ᶠ m in atBot, x (ρ m + (i+1)) = M i (x (ρ m + i)))
    (hz : Tendsto (fun n => x (ρ n)) atBot (𝓝 (y 0))) :
    ∃ s > 0, ∃ D ≥ 0, ∀ᶠ n in atBot,
      ‖x n - y (n-a)‖ ≤ D * Real.exp (-s * |(n:ℝ)-a|) := by
  rw [← prefix_derivative he hd] at hs
  have hshift : Tendsto (fun n : ℤ => n+1) atBot atBot :=
    tendsto_atBot_add_const_right _ 1 tendsto_id
  obtain ⟨k,r,hr,C,hC,h⟩ := hs.left_decay hz
    (period_recurrence hρ hshift hx) (period_fixed hy he) (prefix_diff he hd N)
  have hP : (0:ℤ) < N := by exact_mod_cast hN
  refine ⟨r / N, by positivity, rate_of_sample hN hy hd he (left_ediv _ hP) hρ hx hz hr
    (C := C * Real.exp (-r * k)) (by positivity) ?_⟩
  filter_upwards [eventually_le_atBot k, eventually_le_atBot (0:ℤ)] with n hn h0
  apply (h n hn).trans_eq
  rw [mul_assoc,← Real.exp_add,abs_of_nonpos (by exact_mod_cast h0 : (n:ℝ) ≤ 0)]
  congr 2
  ring

end Split

end Endpoint


namespace Endpoint

/-- The chart used at the end of a full period is the same as at its
beginning. Conjugacy then passes from single returns to the period. -/
theorem product_conjugate {A B : ℤ → Matrix₄} (J : ℤ → Phase ≃L[ℝ] Phase)
    (hc : ∀ n v, B n (J n v) = J (n+1) (A n v)) (N : ℕ) (v : Phase) :
    product B N (J 0 v) = J N (product A N v) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [product,ContinuousLinearMap.comp_apply,ih,hc,product,ContinuousLinearMap.comp_apply,
      Nat.cast_succ]

theorem Split.periodic_conjugate {A B : ℤ → Matrix₄} {N : ℕ}
    (hs : Split (product B N)) (J : ℤ → Phase ≃L[ℝ] Phase)
    (hc : ∀ n v, B n (J n v) = J (n+1) (A n v))
    (hp : Periodic J (N:ℤ)) : Split (product A N) := by
  apply hs.conjugate (J 0)
  intro v
  have h : J (N:ℤ) = J 0 := by simpa using hp 0
  rw [product_conjugate J hc, h]

end Endpoint

namespace Matching.System

open Endpoint Kirchhoff.Hyperbolic

variable {S R : System Plane Plane} {x y : Pair Plane Plane}
  {ε M C L H T : ℝ} {a b : ℤ → Plane} {I : Type*} {c e : ℤ → I} {F : I → Phase → Phase}
  {ρ σ : ℤ → ℤ} {l : Filter ℤ} {off : ℤ} {N : ℕ}

/-- Chart coordinates before subtracting the planar reference. -/
def fullPoint (S : System Plane Plane) (ε : ℝ) (x : Pair Plane Plane)
    (a : ℤ → Plane) (i : ℤ) : Phase :=
  S.point ε x i + (a i,0)

theorem Centered.full_hit (ha : Centered S ε a c F) (hx : S.Solves ε x) (i : ℤ) :
    S.fullPoint ε x a (i+1) = F (c i) (S.fullPoint ε x a i) := by
  rw [fullPoint,(S.solves_iff_hit ε x).mp hx, ha,fullPoint]

theorem Centered.full_derivative (ha : Centered S ε a c F) (hS : S.LocalBounds ε M C L H T)
    (hx : Box ε M x) (i : ℤ) :
    HasFDerivAt (F (c i)) (S.jacobian ε x i) (S.fullPoint ε x a i) := by
  rw [fullPoint, ← hasFDerivAt_comp_add_right]
  have heq : (fun p => F (c i) (p + (a i,0))) =
      fun p => S.hit ε i p + (a (i+1),0) := funext fun p => (ha i p).symm
  rw [heq]
  exact (hS.jacobian_spec hx i).add_const _


theorem fullPoint_periodic {P : ℤ} (hp : Periodic (S.point ε x) P) (ha : Periodic a P) :
    Periodic (S.fullPoint ε x a) P := by
  intro i
  rw [fullPoint,hp,ha,fullPoint]

theorem Centered.translated_hit (ha : Centered S ε a c F) (hx : S.Solves ε x)
    (he : ∀ i, ∀ᶠ m in l, c (ρ m + i) = e i) (i : ℤ) :
    ∀ᶠ m in l, S.fullPoint ε x a (ρ m + (i+1)) = F (e i) (S.fullPoint ε x a (ρ m + i)) := by
  filter_upwards [he i] with m hm
  rw [← add_assoc,ha.full_hit hx,hm]

namespace Tail

variable (h : Tail S R ε x l ρ σ (fun n i => (a (ρ n + i) - b i, 0)))
  (hR : R.LocalBounds ε M C L H T) (hx : Box ε M x) (hs : S.Solves ε x)
  (hu : ∃! z, Box ε M z ∧ R.Solves ε z) (hy : Box ε M y) (hr : R.Solves ε y)

include h hR hx hs hu hy hr in
theorem full_converges [l.NeBot] (i : ℤ) :
    Tendsto (fun n => S.fullPoint ε x a (ρ n + i)) l (𝓝 (R.fullPoint ε y b i)) := by
  have ht := ((h.converges hR hx hs hu hy hr i).add (h.localize i)).add
    (tendsto_const_nhds (x := (b i,(0:Plane))))
  rw [add_zero] at ht
  simpa only [fullPoint, add_assoc, Prod.mk_add_mk, sub_add_cancel, add_zero] using ht


include hR hx hs hu hy hr in
theorem right_exponential
    (h : Tail S R ε x atTop ρ σ (fun n i => (a (ρ n + i) - b i, 0)))
    (ha : Centered S ε a c F) (hb : Centered R ε b e F)
    (he : ∀ i, ∀ᶠ m in atTop, c (ρ m + i) = e i)
    (hρ : ∀ᶠ n in atTop, ρ n = off + n * N)
    (hN : 0 < N) (hper : Periodic (R.fullPoint ε y b) (N:ℤ))
    (hsplit : Split (product (R.jacobian ε y) N)) :
    ∃ s > 0, ∃ D ≥ 0, ∀ᶠ n in atTop,
      ‖S.fullPoint ε x a n - R.fullPoint ε y b (n-off)‖ ≤
        D * Real.exp (-s * |(n:ℝ)-off|) := by
  have hD := hb.full_derivative hR hy
  have hsplit' : Split (product (fun i => fderiv ℝ (F (e i)) (R.fullPoint ε y b i)) N) := by
    rw [show (fun i => fderiv ℝ (F (e i)) (R.fullPoint ε y b i)) = R.jacobian ε y
      from funext fun i => (hD i).fderiv]
    exact hsplit
  exact hsplit'.right_periodic (M := fun i => F (e i)) hN hper
    (fun i => (hD i).differentiableAt) (hb.full_hit hr) hρ (ha.translated_hit hs he)
    (by simpa only [add_zero] using h.full_converges hR hx hs hu hy hr 0)

include hR hx hs hu hy hr in
theorem left_exponential
    (h : Tail S R ε x atBot ρ σ (fun n i => (a (ρ n + i) - b i, 0)))
    (ha : Centered S ε a c F) (hb : Centered R ε b e F)
    (he : ∀ i, ∀ᶠ m in atBot, c (ρ m + i) = e i)
    (hρ : ∀ᶠ n in atBot, ρ n = off + n * N)
    (hN : 0 < N) (hper : Periodic (R.fullPoint ε y b) (N:ℤ))
    (hsplit : Split (product (R.jacobian ε y) N)) :
    ∃ s > 0, ∃ D ≥ 0, ∀ᶠ n in atBot,
      ‖S.fullPoint ε x a n - R.fullPoint ε y b (n-off)‖ ≤
        D * Real.exp (-s * |(n:ℝ)-off|) := by
  have hD := hb.full_derivative hR hy
  have hsplit' : Split (product (fun i => fderiv ℝ (F (e i)) (R.fullPoint ε y b i)) N) := by
    rw [show (fun i => fderiv ℝ (F (e i)) (R.fullPoint ε y b i)) = R.jacobian ε y
      from funext fun i => (hD i).fderiv]
    exact hsplit
  exact hsplit'.left_periodic (M := fun i => F (e i)) hN hper
    (fun i => (hD i).differentiableAt) (hb.full_hit hr) hρ (ha.translated_hit hs he)
    (by simpa only [add_zero] using h.full_converges hR hx hs hu hy hr 0)

end Tail

end Matching.System


namespace Estimate.Route.Coded

open Kirchhoff.Itinerary Kirchhoff.Certificate Kirchhoff.Certificate.Symbolic
open Pendulum Schedule Matching Endpoint

variable {W : Bool → Word} {α L β H ε : ℝ} {p : List Point}
  {S R : Matching.System Point Point} {G : SectionMap} {F : EdgeMap}
  {a b : ℤ → Point} {x y : Matching.Pair Point Point}
  {M C L' H' T : ℝ}
  (hs : Coded connecting W α L β H p ε G F a S)
  (hG : Planar.Tested G) (hc : Connection α L β H p)
  (hR : R.LocalBounds ε M C L' H' T) (hx : Box ε M x) (hx' : S.Solves ε x)
  (hu : ∃! z, Box ε M z ∧ R.Solves ε z) (hy : Box ε M y) (hy' : R.Solves ε y)

include hs hG hc hR hx hx' hu hy hy'

set_option maxRecDepth 4096 in
/-- Exponential convergence in the common fast frame at every elementary hit. -/
theorem issuer_exponential (hr : Coded issuer W α L β H p ε G F b R)
    (hper : Periodic (R.fullPoint ε y (framed (nodes W α L β H p ε issuer) b))
      (hits W ε past : ℤ))
    (hsplit : Split (product (R.jacobian ε y) (hits W ε past))) :
    ∃ s > 0, ∃ D ≥ 0, ∀ᶠ n in atBot,
      ‖S.fullPoint ε x (framed (nodes W α L β H p ε connecting) a) n -
        R.fullPoint ε y (framed (nodes W α L β H p ε issuer) b) (n-0)‖ ≤
        D * Real.exp (-s * |(n:ℝ)-(0:ℤ)|) := by
  have hp := hr.toAligned.issuer_positive
  have he := edges_agree (issuer_labels W α L β H p ε hp)
  exact (hs.issuer_tail hG hc hr x).left_exponential hR hx hx' hu hy hy'
    hs.centers hr.centers he (Eventually.of_forall fun n => by simp) (by exact_mod_cast hp)
    hper hsplit

set_option maxRecDepth 4096 in
/-- Exponential convergence in the common fast frame at every elementary hit. -/
theorem receiver_exponential (hr : Coded receiver W α L β H p ε G F b R)
    (hper : Periodic (R.fullPoint ε y (framed (nodes W α L β H p ε receiver) b))
      (hits W ε (future α L β H) : ℤ))
    (hsplit : Split (product (R.jacobian ε y) (hits W ε (future α L β H)))) :
    ∃ s > 0, ∃ D ≥ 0, ∀ᶠ n in atTop,
      ‖S.fullPoint ε x (framed (nodes W α L β H p ε connecting) a) n -
        R.fullPoint ε y (framed (nodes W α L β H p ε receiver) b) (n-(hitStart W α L β H p ε 1))‖ ≤
        D * Real.exp (-s * |(n:ℝ)-((hitStart W α L β H p ε 1):ℤ)|) := by
  have hp := hr.toAligned.receiver_positive
  have he := edges_agree (receiver_labels W α L β H p ε hp)
  exact (hs.receiver_tail hG hc hr x).right_exponential hR hx hx' hu hy hy'
    hs.centers hr.centers he (Eventually.of_forall fun n => by simp) (by exact_mod_cast hp)
    hper hsplit


section BlockLimits

omit hG hc hR hx hx' hu hy hy' in
theorem issuer_length :
    ∀ᶠ k in atBot, S.blocks.length k = hits W ε past := by
  filter_upwards [eventually_lt_atBot (0:ℤ)] with k hk
  rw [hs.toAligned.length,script,stays,ite_eq_left hk]

omit hG hc hR hx hx' hu hy hy' in
theorem receiver_length :
    ∀ᶠ k in atTop, S.blocks.length k = hits W ε (future α L β H) := by
  filter_upwards [eventually_gt_atTop (0:ℤ)] with k hk
  rw [hs.toAligned.length,script,stays,ite_eq_right (by omega),ite_eq_right (by omega)]

variable {E : Type*} [TopologicalSpace E] {J : ℤ → E} {u : E}

omit hG hc hR hx hx' hu hy hy' in
theorem issuer_translate
    (ht : Tendsto (fun n : ℤ => J (n * hits W ε past)) atBot (𝓝 u)) :
    Tendsto (fun k => J (S.blocks.start k)) atBot (𝓝 u) := by
  apply ht.congr'
  filter_upwards [eventually_le_atBot (0:ℤ)] with n hn
  rw [hs.start,connecting_past W α L β H p ε hn]

omit hG hc hR hx hx' hu hy hy' in
theorem receiver_translate
    (ht : Tendsto (fun n : ℤ => J
      (hitStart W α L β H p ε 1 + n * hits W ε (future α L β H))) atTop (𝓝 u)) :
    Tendsto (fun k => J (S.blocks.start k)) atTop (𝓝 u) := by
  have ht' : Tendsto (fun k : ℤ => k + -1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  apply (ht.comp ht').congr'
  filter_upwards [eventually_ge_atTop (1:ℤ)] with n hn
  rw [hs.start,show hitIndex W α L β H p ε connecting n =
    hitIndex W α L β H p ε connecting (1 + (n + -1)) by congr 1; omega,
    connecting_future W α L β H p ε (by omega)]
  rfl

variable {C' D K T' : ℝ}

set_option maxRecDepth 4096 in
theorem issuer_jacobian (hr : Coded issuer W α L β H p ε G F b R)
    (hS : S.LocalBounds ε M C' D K T')
    (hd : ∀ i, ContDiffAt ℝ 1 (R.hit ε i) (R.point ε y i)) (i : ℤ) :
    Tendsto (fun k => S.jacobian ε x (S.blocks.start k + i)) atBot
      (𝓝 (R.jacobian ε y i)) :=
  hs.issuer_translate (J := fun j => S.jacobian ε x (j+i))
    ((hs.issuer_tail hG hc hr x).jacobian_limit hR hx hx' hS hu hy hy' i (hd i))

set_option maxRecDepth 4096 in
theorem issuer_fullPoint (hr : Coded issuer W α L β H p ε G F b R) (i : ℤ) :
    Tendsto (fun k => S.fullPoint ε x (framed (nodes W α L β H p ε connecting) a)
      (S.blocks.start k + i)) atBot
        (𝓝 (R.fullPoint ε y (framed (nodes W α L β H p ε issuer) b) i)) :=
  hs.issuer_translate
    (J := fun j => S.fullPoint ε x (framed (nodes W α L β H p ε connecting) a) (j+i))
    ((hs.issuer_tail hG hc hr x).full_converges hR hx hx' hu hy hy' i)

set_option maxRecDepth 4096 in
theorem receiver_jacobian (hr : Coded receiver W α L β H p ε G F b R)
    (hS : S.LocalBounds ε M C' D K T')
    (hd : ∀ i, ContDiffAt ℝ 1 (R.hit ε i) (R.point ε y i)) (i : ℤ) :
    Tendsto (fun k => S.jacobian ε x (S.blocks.start k + i)) atTop
      (𝓝 (R.jacobian ε y i)) :=
  hs.receiver_translate (J := fun j => S.jacobian ε x (j+i))
    ((hs.receiver_tail hG hc hr x).jacobian_limit hR hx hx' hS hu hy hy' i (hd i))

set_option maxRecDepth 4096 in
theorem receiver_fullPoint (hr : Coded receiver W α L β H p ε G F b R) (i : ℤ) :
    Tendsto (fun k => S.fullPoint ε x (framed (nodes W α L β H p ε connecting) a)
      (S.blocks.start k + i)) atTop
        (𝓝 (R.fullPoint ε y (framed (nodes W α L β H p ε receiver) b) i)) :=
  hs.receiver_translate
    (J := fun j => S.fullPoint ε x (framed (nodes W α L β H p ε connecting) a) (j+i))
    ((hs.receiver_tail hG hc hr x).full_converges hR hx hx' hu hy hy' i)


omit hG hc hR hx hx' hu hy hy' in
theorem issuer_edges (hr : Coded issuer W α L β H p ε G F b R) (i : ℤ) :
    ∀ᶠ k in atBot, edges (nodes W α L β H p ε connecting) (S.blocks.start k + i) =
      edges (nodes W α L β H p ε issuer) i := by
  have he := edges_agree (issuer_labels W α L β H p ε hr.toAligned.issuer_positive) i
  filter_upwards [eventually_le_atBot (0:ℤ),he] with k hk hk'
  rw [hs.start,connecting_past W α L β H p ε hk]
  exact hk'

omit hG hc hR hx hx' hu hy hy' in
theorem receiver_edges (hr : Coded receiver W α L β H p ε G F b R) (i : ℤ) :
    ∀ᶠ k in atTop, edges (nodes W α L β H p ε connecting) (S.blocks.start k + i) =
      edges (nodes W α L β H p ε receiver) i := by
  have he := edges_agree (receiver_labels W α L β H p ε hr.toAligned.receiver_positive) i
  have ht : Tendsto (fun k : ℤ => k + -1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  filter_upwards [eventually_ge_atTop (1:ℤ),ht.eventually he] with n hn hn'
  rw [hs.start,show hitIndex W α L β H p ε connecting n =
    hitIndex W α L β H p ε connecting (1 + (n + -1)) by congr 1; omega,
    connecting_future W α L β H p ε (by omega)]
  exact hn'

end BlockLimits

end Estimate.Route.Coded

namespace Translated

open Set Matching

variable {E I : Type*} [TopologicalSpace E] {x y z : ℤ → E}
  {c d e : ℤ → I} {j : I}

private theorem covering {F : ℕ → ℤ} {i : ℤ}
    (ht : Tendsto (fun n => x (F n)) atTop (𝓝 (y i)))
    (hc : ∀ᶠ n in atTop, c (F n) = d i) (j : I) :
    ∃ K : Set E, IsCompact K ∧ (∀ n, c (F n) = j → x (F n) ∈ K) ∧
      K ⊆ x '' {n | c n = j} ∪ y '' {n | d n = j} := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  let K₀ := (fun n => x (F n)) '' (Iio N ∩ {n | c (F n) = j})
  have hc₀ : IsCompact K₀ := (((finite_Iio N).inter_of_left _).image _).isCompact
  have hsub : K₀ ⊆ x '' {n | c n = j} := by
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨F n,hn.2,rfl⟩
  by_cases he : d i = j
  · let K₁ : Set E := insert (y i) (range fun n => x (F (n+N)))
    have hc₁ : IsCompact K₁ :=
      (ht.comp (tendsto_add_atTop_nat N)).isCompact_insert_range
    refine ⟨K₀ ∪ K₁, hc₀.union hc₁,?_,union_subset (hsub.trans subset_union_left) ?_⟩
    · intro n hn
      by_cases hn' : n < N
      · exact Or.inl ⟨n,⟨hn',hn⟩,rfl⟩
      · exact Or.inr (Or.inr ⟨n-N,by simp only [Nat.sub_add_cancel (le_of_not_gt hn')]⟩)
    · rintro w (h | ⟨n,rfl⟩)
      · exact Or.inr ⟨i,he,h.symm⟩
      · exact Or.inl ⟨F (n+N),(hN _ (by omega)).trans he,rfl⟩
  · refine ⟨K₀,hc₀,?_,hsub.trans subset_union_left⟩
    intro n hn
    refine ⟨n,⟨?_,hn⟩,rfl⟩
    exact lt_of_not_ge fun h => he ((hN _ h).symm.trans hn)


/-- On one label, the closure of the connecting orbit can add only the
corresponding marks of the two limiting periodic orbits. This also applies
to phase space augmented by fixed parameters. -/
theorem closure_fiber [T2Space E] {s : Partition} {p q : ℕ}
    (hl : ∀ᶠ k in atBot, s.length k = p)
    (hr : ∀ᶠ k in atTop, s.length k = q)
    (hL : ∀ i : ℤ, Tendsto (fun k => x (s.start k+i)) atBot (𝓝 (y i)))
    (hR : ∀ i : ℤ, Tendsto (fun k => x (s.start k+i)) atTop (𝓝 (z i)))
    (hcl : ∀ i : ℤ, ∀ᶠ k in atBot, c (s.start k+i) = d i)
    (hcr : ∀ i : ℤ, ∀ᶠ k in atTop, c (s.start k+i) = e i) (j : I) :
    IsCompact (closure (x '' {n | c n = j})) ∧
    closure (x '' {n | c n = j}) ⊆
      x '' {n | c n = j} ∪ y '' {n | d n = j} ∪ z '' {n | e n = j} := by
  have hs : IsBoundedUnder (· ≤ ·) cofinite s.length := by
    refine ⟨max p q, ?_⟩
    rw [eventually_map, Int.cofinite_eq, eventually_sup]
    exact ⟨hl.mono fun _ hk => hk.le.trans (le_max_left _ _),
      hr.mono fun _ hk => hk.le.trans (le_max_right _ _)⟩
  obtain ⟨N,hN⟩ := hs.bddAbove_range_of_cofinite
  have hp : Tendsto (fun n : ℕ => (n:ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun n : ℕ => -(n:ℤ)) atTop atBot := tendsto_neg_atTop_atBot.comp hp
  choose L hLc hLs hLt using fun i : ℤ =>
    covering (x := x) (y := y) (c := c) (d := d) (i := i)
      (F := fun n => s.start (-(n:ℤ))+i) ((hL i).comp hn) (hn.eventually (hcl i)) j
  choose R hRc hRs hRt using fun i : ℤ =>
    covering (x := x) (y := z) (c := c) (d := e) (i := i)
      (F := fun n => s.start (n:ℤ)+i) ((hR i).comp hp) (hp.eventually (hcr i)) j
  let K := ⋃ i : Fin N, L i.val ∪ R i.val
  have hk : IsCompact K := isCompact_iUnion fun i => (hLc i.val).union (hRc i.val)
  have hsub : closure (x '' {n | c n = j}) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    rintro _ ⟨n,hj,rfl⟩
    have hb : s.length (s.block n) ≤ N := hN ⟨_,rfl⟩
    refine mem_iUnion.mpr ⟨⟨s.offset n,(s.offset_lt n).trans_le hb⟩,?_⟩
    by_cases hk' : s.block n ≤ 0
    · left
      have h := hLs (s.offset n) (-s.block n).toNat
      rw [Int.toNat_of_nonneg (by omega),neg_neg,s.at_offset] at h
      exact h hj
    · right
      have h := hRs (s.offset n) (s.block n).toNat
      rw [Int.toNat_of_nonneg (by omega),s.at_offset] at h
      exact h hj
  refine ⟨hk.of_isClosed_subset isClosed_closure hsub, hsub.trans ?_⟩
  apply iUnion_subset
  intro i
  exact union_subset ((hLt i.val).trans subset_union_left)
    ((hRt i.val).trans (union_subset_union_left _ subset_union_left))


section PeriodicInverse

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : ℤ → V} {A : ℤ → V →L[ℝ] V} {M : ℤ → V → V}
  {a P : ℤ} {ρ : ℤ → ℤ} {l : Filter ℤ} {K : ℝ}

private theorem periodic_value {U : Type*} {w : ℤ → U} (h : Periodic w P) (n : ℤ) :
    w (n%P) = w n := by
  simpa only [Int.cast_id,Int.emod_add_ediv_mul] using (h.int_mul (n/P) (n%P)).symm

private theorem periodic_bound (hP : 0 < P) (hA : Periodic A P) :
    ∃ B, ∀ n, ‖A n‖ ≤ B := by
  obtain ⟨B,hB⟩ := ((finite_Ico (0:ℤ) P).image (fun i => ‖A i‖)).bddAbove
  exact ⟨B,fun n => hB ⟨n%P,⟨Int.emod_nonneg _ hP.ne',Int.emod_lt_of_pos _ hP⟩,
    congrArg norm (periodic_value hA n)⟩⟩

private theorem periodic_rows (hP : 0 < P) (hy : Periodic y P) (hA : Periodic A P)
    (hd : ∀ i, HasFDerivAt (M i) (A i) (y i)) (he : ∀ i, y (i+1) = M i (y i))
    (hdiv : Tendsto (fun n : ℤ => n/P) l l)
    (hρ : ∀ᶠ n in l, ρ n = a + n * P)
    (hx : ∀ i, ∀ᶠ m in l, x (ρ m + (i+1)) = M i (x (ρ m+i)))
    (ht : ∀ i, Tendsto (fun m => x (ρ m+i)) l (𝓝 (y i))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, ‖x (a+n) - y n‖ ≤ 1 ∧
      ‖x (a+(n+1)) - y (n+1) - A n (x (a+n) - y n)‖ ≤ δ * ‖x (a+n) - y n‖ := by
  have h : ∀ᶠ m in l, ∀ i ∈ Ico (0:ℤ) P, ‖x (ρ m+i) - y i‖ ≤ 1 ∧
      ‖x (ρ m+(i+1)) - y (i+1) - A i (x (ρ m+i) - y i)‖ ≤
        δ * ‖x (ρ m+i) - y i‖ := by
    apply (eventually_all_finite (finite_Ico _ _)).mpr
    intro i _
    have hb := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hd i)) hδ
    filter_upwards [hx i,(ht i).eventually hb,
      (ht i).eventually (ball_mem_nhds _ zero_lt_one)] with m hm h₁ h₂
    rw [hm, he]
    exact ⟨by rw [← dist_eq_norm]; exact (mem_ball.mp h₂).le,h₁⟩
  have hy' : Periodic (fun i => y (i+1)) P := fun i => by
    change y (i+P+1) = y (i+1)
    rw [show i + P + 1 = i + 1 + P by omega, hy]
  filter_upwards [hdiv.eventually (hρ.and h)] with n hn
  have H := hn.2 (n%P) ⟨Int.emod_nonneg _ hP.ne',Int.emod_lt_of_pos _ hP⟩
  have hm : ρ (n/P) + n%P = a+n := by
    rw [hn.1]
    have := Int.emod_add_ediv_mul n P
    omega
  have hn' : y (n%P+1) = y (n+1) := periodic_value hy' n
  rw [← add_assoc (ρ (n/P)),hm,add_assoc a n,periodic_value hy n,hn',periodic_value hA n] at H
  exact H


/-- A bounded inverse along the periodic right endpoint suffices for exponential
convergence through every return. Only pointwise differentiability there is used. -/
theorem right_exponential_of_inverse
    (hP : 0 < P) (hy : Periodic y P) (hA : Periodic A P)
    (hd : ∀ i, HasFDerivAt (M i) (A i) (y i)) (he : ∀ i, y (i+1) = M i (y i))
    (hi : Bilateral.HasInverse A (fun _ => 1) K)
    (hρ : ∀ᶠ n in atTop, ρ n = a + n * P)
    (hx : ∀ i, ∀ᶠ m in atTop, x (ρ m + (i+1)) = M i (x (ρ m+i)))
    (ht : ∀ i, Tendsto (fun m => x (ρ m+i)) atTop (𝓝 (y i))) :
    ∃ r > 0, ∃ C ≥ 0, ∀ᶠ n in atTop, dist (x n) (y (n-a)) ≤ C * Real.exp (-r * |(n:ℝ)|) := by
  obtain ⟨_,hb⟩ := periodic_bound hP hA
  obtain ⟨G,_,_,hG,_⟩ := hi.equiv hb
  obtain ⟨δ,hδ,r,hr,D,hD,h⟩ := Persistence.decay_tails hG
  have hdiv : Tendsto (fun n : ℤ => n/P) atTop atTop := by
    simpa only [sub_zero] using right_ediv 0 hP
  obtain ⟨k,hk⟩ := eventually_atTop.mp (periodic_rows hP hy hA hd he hdiv hρ hx ht hδ)
  let z : ℤ →ᵇ V := ofNormedAddCommGroupDiscrete
    (fun i => if k ≤ i then x (a+i) - y i else 0) 1 fun i => by
      split
      · exact (hk i (by assumption)).1
      · simp
  have hz (i : ℤ) (h : k ≤ i) : z i = x (a+i) - y i := ite_eq_left h
  have hd' := (h k z).1 (by
    intro i hi
    rw [hz (i+1) (by omega),hz i (by omega)]
    exact (hk i hi).2)
  refine ⟨r,hr,D * ‖z‖ * Real.exp (r * (a+k:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (a+k), eventually_ge_atTop (0:ℤ)] with n hn hn'
  have hkn : k ≤ n-a := by omega
  have hm := hd' (n-a) hkn
  rw [hz _ hkn,show a + (n-a) = n by omega] at hm
  rw [dist_eq_norm]
  refine hm.trans_eq ?_
  rw [mul_assoc (D * ‖z‖),← Real.exp_add,abs_of_nonneg (by exact_mod_cast hn' :
      (0:ℝ) ≤ n),Int.cast_sub]
  congr 2
  ring

/-- A bounded inverse along the periodic left endpoint suffices for exponential
convergence through every return. Only pointwise differentiability there is used. -/
theorem left_exponential_of_inverse
    (hP : 0 < P) (hy : Periodic y P) (hA : Periodic A P)
    (hd : ∀ i, HasFDerivAt (M i) (A i) (y i)) (he : ∀ i, y (i+1) = M i (y i))
    (hi : Bilateral.HasInverse A (fun _ => 1) K)
    (hρ : ∀ᶠ n in atBot, ρ n = a + n * P)
    (hx : ∀ i, ∀ᶠ m in atBot, x (ρ m + (i+1)) = M i (x (ρ m+i)))
    (ht : ∀ i, Tendsto (fun m => x (ρ m+i)) atBot (𝓝 (y i))) :
    ∃ r > 0, ∃ C ≥ 0, ∀ᶠ n in atBot, dist (x n) (y (n-a)) ≤ C * Real.exp (-r * |(n:ℝ)|) := by
  obtain ⟨_,hb⟩ := periodic_bound hP hA
  obtain ⟨G,_,_,hG,_⟩ := hi.equiv hb
  obtain ⟨δ,hδ,r,hr,D,hD,h⟩ := Persistence.decay_tails hG
  have hdiv : Tendsto (fun n : ℤ => n/P) atBot atBot := by
    simpa only [sub_zero] using left_ediv 0 hP
  obtain ⟨k,hk⟩ := eventually_atBot.mp (periodic_rows hP hy hA hd he hdiv hρ hx ht hδ)
  let z : ℤ →ᵇ V := ofNormedAddCommGroupDiscrete
    (fun i => if i ≤ k then x (a+i) - y i else 0) 1 fun i => by
      split
      · exact (hk i (by assumption)).1
      · simp
  have hz (i : ℤ) (h : i ≤ k) : z i = x (a+i) - y i := ite_eq_left h
  have hd' := (h k z).2 (by
    intro i hi
    rw [hz (i+1) (by omega),hz i (by omega)]
    exact (hk i hi.le).2)
  refine ⟨r,hr,D * ‖z‖ * Real.exp (-r * (a+k:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_le_atBot (a+k), eventually_le_atBot (0:ℤ)] with n hn hn'
  have hkn : n-a ≤ k := by omega
  have hm := hd' (n-a) hkn
  rw [hz _ hkn,show a + (n-a) = n by omega] at hm
  rw [dist_eq_norm]
  refine hm.trans_eq ?_
  rw [mul_assoc (D * ‖z‖),← Real.exp_add,abs_of_nonpos (by exact_mod_cast hn' :
      (n:ℝ) ≤ 0),Int.cast_sub]
  congr 2
  ring

end PeriodicInverse

end Translated

end Kirchhoff.Slow
