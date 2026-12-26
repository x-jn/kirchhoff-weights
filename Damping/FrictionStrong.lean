module

public import Damping.FrictionTime
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.FDeriv.Linear

@[expose] public section

/-!
# From the strong class of Ghisi and Gobbino to the spectral equation

We can work with an arbitrary real Hilbert space and its isometric
coefficient map. The zero slot can be identically zero, as for the sine
basis. All graph vectors and the two derivatives are H-valued. We derive
the D-continuity and modal equation needed for uniqueness from these data.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace Damping.Friction

open Damping.Local

abbrev SeqSpace := lp (fun _ : ℕ => ℝ) 2

theorem count_integral_of_hasSum {f : ℕ → ℝ} {s : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hs : HasSum f s) :
    Integrable f Measure.count ∧ (∫ n, f n ∂Measure.count) = s := by
  have hi : Integrable f Measure.count := by
    rw [integrable_count_iff]
    exact hs.summable.congr (fun n => (Real.norm_of_nonneg (hf n)).symm)
  refine ⟨hi, ?_⟩
  rw [integral_countable hi]
  simpa [measureReal_def] using hs.tsum_eq

theorem coeff_squares (x : SeqSpace) : HasSum (fun n => (x n)^2) (‖x‖^2) := by
  simpa [Real.norm_eq_abs] using lp.hasSum_norm (by simp) x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The vector identities of D=√A and A in the chosen spectral coordinates.
Here x,v,d,b,a represent u,u',Du,Du',Au. -/
structure Diagonal (F : H →ₗᵢ[ℝ] SeqSpace) (x v d b a : H) : Prop where
  sqrtU : ∀ n, (F d) n = (n:ℝ) * (F x) n
  sqrtV : ∀ n, (F b) n = (n:ℝ) * (F v) n
  fullU : ∀ n, (F a) n = (n:ℝ)^2 * (F x) n

variable {F : H →ₗᵢ[ℝ] SeqSpace}
  {x v d b a x' v' d' b' a' : H}

theorem Diagonal.sub (h : Diagonal F x v d b a)
    (h' : Diagonal F x' v' d' b' a') :
    Diagonal F (x-x') (v-v') (d-d') (b-b') (a-a') := by
  constructor
  · intro n
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, h.sqrtU, h'.sqrtU, mul_sub]
  · intro n
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, h.sqrtV, h'.sqrtV, mul_sub]
  · intro n
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, h.fullU, h'.fullU, mul_sub]

theorem Diagonal.strain_eq (h : Diagonal F x v d b a) :
    strain Measure.count freq (F x) = ‖d‖ ^ 2 := by
  have hsum := coeff_squares (F d)
  rw [F.norm_map] at hsum
  have hdi := count_integral_of_hasSum (fun _ => sq_nonneg _) hsum
  simp only [strain, freq, smul_eq_mul, Real.norm_eq_abs, sq_abs, ← h.sqrtU]
  exact hdi.2

def major (F : H →ₗᵢ[ℝ] SeqSpace) (x v d b a : H) (n : ℕ) : ℝ :=
  (F x n)^2 + 2 * ((F d n)^2 + (F v n)^2) + ((F a n)^2 + (F b n)^2)

def total (x v d b a : H) : ℝ :=
  ‖x‖^2 + 2 * (‖d‖^2 + ‖v‖^2) + (‖a‖^2 + ‖b‖^2)

theorem major_integral (F : H →ₗᵢ[ℝ] SeqSpace) (x v d b a : H) :
    Integrable (major F x v d b a) Measure.count ∧
      (∫ n, major F x v d b a n ∂Measure.count) = total x v d b a := by
  apply count_integral_of_hasSum (fun n => by unfold major; positivity)
  have h (x : H) : HasSum (fun n => (F x n)^2) (‖x‖^2) := by
    simpa only [F.norm_map] using coeff_squares (F x)
  exact ((h x).add (((h d).add (h v)).mul_left 2)).add ((h a).add (h b))

theorem Diagonal.graph_bound (h : Diagonal F x v d b a) (n : ℕ) :
    graph n (F x n) (F v n) ≤ major F x v d b a n := by
  have hc : 1 + (n:ℝ) ≤ 2 + (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hs := mul_le_mul_of_nonneg_right hc
    (add_nonneg (sq_nonneg ((n:ℝ)*F x n)) (sq_nonneg (F v n)))
  rw [graph_eq, major, h.sqrtU n, h.sqrtV n, h.fullU n]
  linarith only [hs]

theorem Diagonal.domain (h : Diagonal F x v d b a) :
    InDomain Measure.count freq (F x) (F v) := by
  apply from_graph
  exact (major_integral F x v d b a).1.mono_nonneg
    (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun n => graph_nonneg n _ _) (Eventually.of_forall h.graph_bound)

theorem Diagonal.integral_bound (h : Diagonal F x v d b a) :
    (∫ n, graph n (F x n) (F v n) ∂Measure.count) ≤ total x v d b a := by
  obtain ⟨hi, he⟩ := major_integral F x v d b a
  rw [← he]
  exact integral_mono (graph_integrable h.domain) hi h.graph_bound

variable {ε : ℝ} {J : Set ℝ} {u₀ v₀ : ℕ → ℝ} {U V W D B A : ℝ → H}

/-- A strong path in the class (4.3) of Ghisi and Gobbino, expressed
using the graph vectors of √A and A. The time derivatives are derivatives
of H-valued maps. The equation is a vector identity in H. -/
structure Strong (F : H →ₗᵢ[ℝ] SeqSpace) (ε : ℝ) (J : Set ℝ) (u₀ v₀ : ℕ → ℝ)
    (U V W D B A : ℝ → H) : Prop where
  start : 0 ∈ J
  zeroSlot : u₀ 0 = 0 ∧ v₀ 0 = 0
  initialU : ⇑(F (U 0)) = u₀
  initialV : ⇑(F (V 0)) = v₀
  diag : ∀ t ∈ J, Diagonal F (U t) (V t) (D t) (B t) (A t)
  dU : ∀ t ∈ J, HasDerivWithinAt U (V t) J t
  dV : ∀ t ∈ J, HasDerivWithinAt V (W t) J t
  dD : ∀ t ∈ J, HasDerivWithinAt D (B t) J t
  contW : ContinuousOn W J
  contB : ContinuousOn B J
  contA : ContinuousOn A J
  equation : ∀ t ∈ J, ε • W t + V t + (1 + ‖D t‖^2) • A t = 0

def coeff (F : H →ₗᵢ[ℝ] SeqSpace) (U : ℝ → H) (t : ℝ) (n : ℕ) : ℝ := F (U t) n

theorem coeff_deriv {t : ℝ} {y : H} (F : H →ₗᵢ[ℝ] SeqSpace) (n : ℕ)
    (h : HasDerivWithinAt U y J t) :
    HasDerivWithinAt (fun s => coeff F U s n) (F y n) J t := by
  let L := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).comp F.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h

theorem Strong.graph_cont (h : Strong F ε J u₀ v₀ U V W D B A) (t : ℝ) (ht : t ∈ J) :
    Tendsto (fun s => ∫ n, graph n (coeff F U s n - coeff F U t n)
      (coeff F V s n - coeff F V t n) ∂Measure.count) (𝓝[J] t) (𝓝 0) := by
  let Z (s : ℝ) := total (U s - U t) (V s - V t) (D s - D t) (B s - B t) (A s - A t)
  have hc (X : ℝ → H) (hX : ContinuousWithinAt X J t) :
      ContinuousWithinAt (fun s => ‖X s - X t‖^2) J t :=
    (hX.sub continuousWithinAt_const).norm.pow 2
  have hU := hc U (h.dU t ht).continuousWithinAt
  have hV := hc V (h.dV t ht).continuousWithinAt
  have hD := hc D (h.dD t ht).continuousWithinAt
  have hB := hc B (h.contB t ht)
  have hA := hc A (h.contA t ht)
  have hz : ContinuousWithinAt Z J t :=
    (hU.add (continuousWithinAt_const.mul (hD.add hV))).add (hA.add hB)
  have hz₀ : Z t = 0 := by simp [Z, total]
  have htend := hz.tendsto
  rw [hz₀] at htend
  apply squeeze_zero' _ _ htend
  · exact Eventually.of_forall fun _ => integral_nonneg fun n => graph_nonneg n _ _
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hd := ((h.diag s hs).sub (h.diag t ht)).integral_bound
    rw [map_sub, map_sub] at hd
    exact hd

theorem Strong.toPhysical (he : 0 < ε) (h : Strong F ε J u₀ v₀ U V W D B A) :
    Physical ε J u₀ v₀ (coeff F U) (coeff F V) := by
  refine ⟨h.zeroSlot.1, h.zeroSlot.2, h.start, fun t ht => (h.diag t ht).domain,
    h.graph_cont, Measure.ae_count_iff.mpr fun n => ?_⟩
  refine ⟨congrFun h.initialU n, congrFun h.initialV n,
    fun t ht => coeff_deriv F n (h.dU t ht), ?_⟩
  intro t ht
  have hq : ε * F (W t) n + F (V t) n +
      (1 + ‖D t‖^2) * F (A t) n = 0 := by
    have heq := congrArg F (h.equation t ht)
    rw [map_add, map_add, map_smul, map_smul, map_zero] at heq
    exact congrArg (fun z : SeqSpace => z n) heq
  rw [(h.diag t ht).fullU] at hq
  convert coeff_deriv F n (h.dV t ht) using 1
  change (-(freq n * ((1 + strain Measure.count freq (F (U t))) / ε))) *
    (freq n * (F (U t) n)) - 2 * (1/(2 * ε)) * (F (V t) n) = F (W t) n
  rw [(h.diag t ht).strain_eq]
  unfold freq
  field_simp
  linarith only [hq]

end Damping.Friction
