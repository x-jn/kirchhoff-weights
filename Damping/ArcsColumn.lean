module

public import Damping.ArcsBox

@[expose] public section

/-!
# Observing the stopped original transfer

The external label is retained only on a return. Its time of arrival
is that of the active trajectory and is generally different for each
input. A unit column is adjoined as one observed oscillator. Pairing
with the active system permits a single transverse comparison.
-/

noncomputable section

namespace Damping.Arcs

open Set Kirchhoff
open Kirchhoff.Cascade.PassiveTransfer (Op Pair)
open Kirchhoff.Cascade.ShortArcs (state_le coords_le)
open Kirchhoff.Gevrey.EventDiff (outputError_nonneg)

def asColumn (z : Pair) : Modal.State Unit := (fun _ => z.1, fun _ => z.2)

def column (k : ℝ) (c : ℝ → ℝ) (ρ : ℝ) (z : Pair) (u : ℝ) : Modal.State Unit :=
  asColumn (Oop k c ρ u z)

variable {H T ε P E D m k ρ η d s t S U l r : ℝ} {a b c q : ℝ → ℝ} {z : Pair}

theorem asColumn_norm (z : Pair) : ‖asColumn z‖ = ‖z‖ := by
  apply le_antisymm
  · apply state_le (norm_nonneg _)
    exact fun _ => ⟨le_amp_fst _ _,le_amp_snd _ _⟩
  · exact amp_le (coords_le (asColumn z) ()).1 (coords_le (asColumn z) ()).2

theorem column_zero (hc : Continuous c) (k ρ : ℝ) (z : Pair) :
    column k c ρ z 0 = asColumn z := by
  rw [column,Oop.zero hc]
  rfl

theorem column_track (hc : Continuous c) (hd : d = ρ*k) (T : ℝ) (z : Pair) :
    Track T (fun _ => ρ) (fun _ => d) c (column k c ρ z) := by
  intro t ht
  obtain ⟨hx,hv⟩ := Oop.solves hc hd T z t ht
  have ha : HasDerivWithinAt (fun u (_ : Unit) => (Oop k c ρ u z).1)
      (fun _ => ρ * (Oop k c ρ t z).2) (Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun _ => hx
  have hb : HasDerivWithinAt (fun u (_ : Unit) => (Oop k c ρ u z).2)
      (fun _ => -ρ*c t*(Oop k c ρ t z).1 - 2*d*(Oop k c ρ t z).2) (Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun _ => hv
  refine (ha.prodMk hb).congr_deriv ?_
  apply Prod.ext <;> funext i
  · simp [motion,friction,Cascade.ShortArcs.drift,column,asColumn]
  · simp [motion,friction,Cascade.ShortArcs.drift,column,asColumn]
    ring

theorem column_trace (h : Control H T c) (hc : Continuous c)
    (hρ : |ρ| ≤ H) (hd : d = ρ*k) (hd₀ : 0 ≤ d) (hd₁ : d ≤ H) (hz : ‖z‖ ≤ 1) :
    Trace (traceBound H T) T (fun _ => ρ) (fun _ => d) c (column k c ρ z) := by
  have hH := h.pos.le
  have hh := traceBound_ge hH T
  refine ⟨h.enlarge hh, fun _ => hρ.trans hh, fun _ => hd₀, fun _ => hd₁.trans hh,
    ?_, column_track hc hd T z⟩
  intro u hu
  subst d
  rw [column, asColumn_norm]
  have hF := factor_nonneg hH T
  exact ((Oop k c ρ u).le_opNorm z).trans
    ((mul_le_mul (h.original hc hu hd₀) hz (norm_nonneg _) hF).trans
      ((mul_le_mul_of_nonneg_left h.one hF).trans (le_add_of_nonneg_left hH)))


theorem ScalarBox.columns (h : ScalarBox T ε P a b c q)
    (ha : Control H T a) (hb : Control H T b) (hc : Control H T c) (hq : Control H T q)
    (ha' : Continuous a) (hb' : Continuous b) (hc' : Continuous c) (hq' : Continuous q)
    (hρ : |ρ| ≤ H) (hη : |η| ≤ H) (hd : d = ρ*k) (hd₀ : 0 ≤ d) (hd₁ : d ≤ H)
    (hρη : |ρ-η| ≤ ε) (hdε : |d| ≤ ε) (hz : ‖z‖ ≤ 1) :
    Box (traceBound H T) T ε P (fun _ => ρ) (fun _ => d) (fun _ => η) a b c q
      (column k a ρ z) (column k b ρ z) (column 0 c η z) (column 0 q η z) := by
  have hzero : (0:ℝ) = η * 0 := (mul_zero η).symm
  have hH := ha.pos.le
  refine ⟨h, column_trace ha ha' hρ hd hd₀ hd₁ hz, column_trace hb hb' hρ hd hd₀ hd₁ hz,
    column_trace hc hc' hη hzero le_rfl hH hz, column_trace hq hq' hη hzero le_rfl hH hz,
    fun _ => hρη, fun _ => hdε, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [column_zero ha',column_zero hb',column_zero hc',column_zero hq',
    h.small,h.change,mul_nonneg h.small h.change]

theorem stopCost_nonneg (hH : 0 ≤ H) (hm : 0 < m) (T : ℝ) : 0 ≤ stopCost H T m :=
  mul_nonneg (outputError_nonneg (zero_le_one.trans (stopSize_ge hH)) hm)
    (zero_le_one.trans (stopTol_ge hH T))

/-- A scalar transversality condition on the active state also
controls each column evaluated at the same four stops. -/
theorem Sweep.observed {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f g F G df dF dG : ℝ → V} {y w Y W' dy dY dW : ℝ → W}
    (h : Sweep H T ε P f g F G df dF dG) (ho : Sweep H T ε P y w Y W' dy dY dW)
    {ℓ : V →L[ℝ] ℝ} (hℓ : ∀ z, |ℓ z| ≤ ‖z‖)
    (hH : 0 ≤ H) (hm : 0 < m) (hP : 0 ≤ P)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hS : S ∈ Icc 0 T) (hU : U ∈ Icc 0 T)
    (hW : Icc l r ⊆ Icc (0:ℝ) T) (hSl : S ∈ Icc l r) (hUl : U ∈ Icc l r)
    (hfz : ℓ (f s) = 0) (hgz : ℓ (g t) = 0) (hFz : ℓ (F S) = 0) (hGz : ℓ (G U) = 0)
    (hv : ∀ u ∈ Icc l r, m ≤ ℓ (dF u))
    (hε : stopTol H T * ε ≤ m/2) (hsS : |s-S| ≤ ε) (htU : |t-U| ≤ ε) :
    ‖(y s - w t) - (Y S - W' U)‖ ≤ stopCost H T m * ε * P := by
  let p := ℓ.comp (ContinuousLinearMap.fst ℝ V W)
  have hp (x : V × W) : |p x| ≤ ‖x‖ := (hℓ x.1).trans (norm_fst_le x)
  have hh := (h.prod ho).stop hp hH hm hP hs ht hS hU hW hSl hUl
    hfz hgz hFz hGz hv hε hsS htU
  exact (norm_snd_le _).trans hh.2.2


theorem asColumn_sub (x y : Pair) : asColumn x - asColumn y = asColumn (x-y) := rfl

theorem op_sub_apply (x y : Op) (z : Pair) : (x-y) z = x z - y z := rfl

theorem mixed_column_norm (k ρ η s t S U : ℝ) (a b c q : ℝ → ℝ) (z : Pair) :
    ‖column k a ρ z s - column k b ρ z t - (column 0 c η z S - column 0 q η z U)‖ =
      ‖(Oop k a ρ s - Oop k b ρ t - (Oop 0 c η S - Oop 0 q η U)) z‖ := by
  simp only [column, asColumn_sub, asColumn_norm, op_sub_apply]

/-- A bound for the original transfer in operator norm, retaining
both moving endpoint terms. -/
theorem Sweep.original {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f g F G df dF dG : ℝ → V}
    (h : Sweep (traceBound H T) T E D f g F G df dF dG)
    (p : ScalarBox T ε P a b c q)
    (ha : Control H T a) (hb : Control H T b) (hc : Control H T c) (hq : Control H T q)
    (ha' : Continuous a) (hb' : Continuous b) (hc' : Continuous c) (hq' : Continuous q)
    (hρ : |ρ| ≤ H) (hη : |η| ≤ H) (hd : d = ρ*k) (hd₀ : 0 ≤ d) (hd₁ : d ≤ H)
    (hρη : |ρ-η| ≤ ε) (hdε : |d| ≤ ε)
    (hE : relax (traceBound H T) T * ε ≤ E) (hD : relax (traceBound H T) T * P ≤ D)
    (hmix : ∀ u ∈ Icc 0 T, |a u - b u - (c u - q u)| ≤ E * D)
    {ℓ : V →L[ℝ] ℝ} (hℓ : ∀ z, |ℓ z| ≤ ‖z‖) (hm : 0 < m)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hS : S ∈ Icc 0 T) (hU : U ∈ Icc 0 T)
    (hW : Icc l r ⊆ Icc (0:ℝ) T) (hSl : S ∈ Icc l r) (hUl : U ∈ Icc l r)
    (hfz : ℓ (f s) = 0) (hgz : ℓ (g t) = 0) (hFz : ℓ (F S) = 0) (hGz : ℓ (G U) = 0)
    (hv : ∀ u ∈ Icc l r, m ≤ ℓ (dF u))
    (hε : stopTol (traceBound H T) T * E ≤ m/2) (hsS : |s-S| ≤ E) (htU : |t-U| ≤ E) :
    ‖Oop k a ρ s - Oop k b ρ t - (Oop 0 c η S - Oop 0 q η U)‖ ≤
      stopCost (traceBound H T) T m * E * D := by
  have hH := ha.pos.le.trans (traceBound_ge ha.pos.le T)
  have hE₀ := (abs_nonneg _).trans hsS
  have hD₀ := p.change.trans ((le_mul_of_one_le_left p.change
    (relax_ge hH ha.time)).trans hD)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_nonneg (mul_nonneg (stopCost_nonneg hH hm T) hE₀) hD₀) ?_
  intro z hz
  have hh := p.columns ha hb hc hq ha' hb' hc' hq' hρ hη hd hd₀ hd₁ hρη hdε hz.le
  have hp := h.observed (hh.column hE hD hmix) hℓ hH hm hD₀ hs ht hS hU hW hSl hUl
    hfz hgz hFz hGz hv hε hsS htU
  rw [mixed_column_norm] at hp
  exact hp

end Damping.Arcs
