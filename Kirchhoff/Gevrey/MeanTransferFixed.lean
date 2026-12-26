module

public import Kirchhoff.Gevrey.MeanTransferPast
public import Kirchhoff.Gevrey.MeanTransferFuture
public import Kirchhoff.Gevrey.Pattern
public import Kirchhoff.Gevrey.ShortFixed
public import Kirchhoff.Gevrey.ScaleWindow

@[expose] public section

/-!
# Both far bounds for the fixed-energy clipped scheme

The coefficient is evaluated at the actual fixed input of each step, with
zero offsets. Neither the frequency scale nor the cutoff enters the choice
of the width or initial threshold. A single pair of aggregate estimates is
required on the particular trajectory under study only.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer.Fixed

open Real Set Finset Filter Averaging Cascade Trial
open Gluing (Pair)
open Trial.ArcTable (fixedInput fixedArc fixedTransfer fixedTransfer_step)
open scoped Topology

variable {B : Box} {K J R N : ℕ} {w : ℕ → ℕ} {p : Pattern B K}
  {x : Table N w Pair} {time : Table N w Pair → Node N w → ℝ}
  {V Z H : ℝ}

abbrev ω (h : Frequencies.Admissible R p.freq) (i : Mode N) := freq (h.embedding i.val)

abbrev σ (B : Box) (R j : ℕ) : ℝ := R * B.a^j

abbrev matrix (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) :=
  fixedTransfer B.β B.E (ω h) (σ B R) time x

def arcs (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) (k : ℕ) :
    Far.Arc (Mode N) :=
  outgoing ⟨0, 0, 0⟩ (fun s : Node N w =>
    ⟨rates (ω h) (σ B R) s, fixedInput B.β B.E x s, time x s⟩) k

variable {h : Frequencies.Admissible R p.freq}

theorem arcs_step (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) {s t : Node N w}
    (st : Step s t) :
    arcs h time x (stamp s) =
      ⟨rates (ω h) (σ B R) s, fixedInput B.β B.E x s, time x s⟩ := by
  rw [arcs,st.outgoing_eq]

theorem arcs_action (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    (k : ℕ) (hk : k < Path.cut w N) (i : Mode N) :
    matrix h time x k i = (arcs h time x k).action B.β i := by
  obtain ⟨s,t,st,rfl⟩ := step_at (N := N) (w := w) hk
  rw [matrix,fixedTransfer_step B.β B.E _ _ time x st i,arcs_step _ _ _ st]
  rfl

theorem arcs_scaled (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) :
    Far.Scaled R p.freq B.a w (arcs h time x) := by
  intro s t st i
  rw [arcs_step _ _ _ st]
  dsimp only [rates, Frequencies.ρ, ω, σ]
  rw [h.freq_embedding]

/-- The observed mean in the native units of the outgoing step. -/
theorem arcs_mean (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair)
    {s t : Node N w} (st : Step s t) :
    Raw.mean (arcs h time x) B.β (stamp s) =
      (Segment.mk (fun u => Modal.coeff B.β
        (fixedArc B.β B.E (ω h) (σ B R) x s u)) (time x s)).mean := by
  rw [Raw.mean,arcs_step _ _ _ st]
  rfl

/-- The only single-step hypotheses are the upper and lower durations and
the existing short-time control of the true fixed-energy dynamics. -/
structure Local (H : ℝ) (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) : Prop where
  duration : ∀ s t, Step s t → time x s ∈ Icc (B.d/2) B.D
  short : ∀ s t, Step s t → ShortFixed.Control B.β B.E H B.D (ω h) (σ B R) x s

theorem Local.valid (ha : Local H h time x) (k : ℕ) (hk : k < Path.cut w N) :
    Far.Arc.Valid (B.β/2) B.β (ShortArcs.ceiling B.β B.E) H B.D B.β (arcs h time x k) := by
  obtain ⟨s,t,st,rfl⟩ := step_at (N := N) (w := w) hk
  rw [arcs_step _ _ _ st]
  have h₁ := ha.short s t st
  have ht := ha.duration s t st
  exact ⟨(half_pos B.hd).le.trans ht.1,ht.2,h₁.hb,h₁.hbβ,h₁.hρ,h₁.he,
    (activeModes s)ᶜ,h₁.hH,h₁.hw⟩

def major (B : Box) (H : ℝ) :=
  max B.D (Far.Arc.control (B.β/2) B.β (ShortArcs.ceiling B.β B.E) H)

/-- The means and the coefficient jumps can have separate constants.
Both constants may depend on the band width. -/
structure Uniform (B : Box) (H Z V : ℝ) (K J : ℕ) : Prop where
  past : Past.Budget (major B H) Z B.a B.shift B.L B.U B.ξ J K (Causal.budget K)
  future : Future.Budget (major B H) V B.a B.shift B.L B.U B.ξ J K (Causal.budget K)
  absorb : ∀ l, 2 * Real.exp (B.ξ * B.H J l / 2) ≤ Real.exp (B.ξ * B.H J l)

theorem eventual_absorb (B : Box) :
    ∀ᶠ J : ℕ in atTop, ∀ l, 2 * Real.exp (B.ξ * B.H J l / 2) ≤ Real.exp (B.ξ * B.H J l) := by
  have ht : Tendsto (fun J : ℕ => B.ξ * (J:ℝ)^2 / 2) atTop atTop :=
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      B.hξ).atTop_div_const two_pos
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with J hJ l
  have hl : (J:ℝ)^2 ≤ B.H J l := Scale.H_sq_le B.ha B.hshift B.hratio J l
  have h₁ := mul_le_mul_of_nonneg_left hl B.hξ.le
  have h₂ : 2 ≤ Real.exp (B.ξ * B.H J l / 2) :=
    le_trans (by linarith only [hJ,h₁]) (Real.add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add,add_halves])

theorem eventual_uniform (B : Box) (H : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ Z ≥ (0:ℝ), ∀ V ≥ (0:ℝ),
      ∀ᶠ J : ℕ in atTop, Uniform B H Z V K J := by
  have hm : 0 < major B H := B.hD.trans_le (le_max_left ..)
  filter_upwards [Past.eventual_budget B.ha B.hshift hm B.hL B.U B.hξ,
    Future.eventual_budget B.ha B.hshift (major B H) B.hL B.U B.hξ] with K h₀ h₁
  intro Z hZ V hV
  filter_upwards [h₀ (Causal.budget K) Z hZ, h₁ (Causal.budget K) V hV,
    eventual_absorb B] with J h₂ h₃ h₄
  exact ⟨h₂,h₃,h₄⟩

/-- Observations on just one trajectory, without any matching requirements
on the passive switch step. -/
structure Observed (H Z V : ℝ) (h : Frequencies.Admissible R p.freq)
    (time : Table N w Pair → Node N w → ℝ) (x : Table N w Pair) : Prop extends
    Local H h time x where
  jumps : Raw.Cap N w (Raw.jump (arcs h time x) B.β) Z
  means : Raw.Cap N w (Raw.increment (arcs h time x) B.β) V

def Outside (w : ℕ → ℕ) (K N l s t : ℕ) : Prop :=
  max s t ≤ Path.cut w (l-K) ∨ Path.cut w (min N (l+K+1)) ≤ min s t

theorem Outside.symm {s t l : ℕ} (h : Outside w K N l s t) : Outside w K N l t s := by
  simpa only [Outside, max_comm t s, min_comm t s] using h

namespace Uniform

variable {s t : ℕ} {i : Mode N} {y : ℕ → Pair}

/-- Arbitrary chronological prefixes and slices, in either direction. -/
theorem distortion (hu : Uniform B H Z V K J) (hw : Causal.Window K (B.base J) w)
    (ha : Observed H Z V h time x) (i : Mode N)
    (hy : ∀ k < Path.cut w N, y (k+1) = matrix h time x k i (y k))
    (hs : s ≤ Path.cut w N) (ht : t ≤ Path.cut w N)
    (hf : Outside w K N i.val.1 s t) :
    Distortion (B.ξ * B.H J i.val.1) (pairSq (y s)) (pairSq (y t)) := by
  have hμ := half_pos B.hβ.1
  have hm : Far.Arc.control (B.β/2) B.β (ShortArcs.ceiling B.β B.E) H ≤ major B H :=
    le_max_right ..
  have hd : B.D ≤ major B H := le_max_left ..
  have hc := arcs_scaled h time x
  have hl := (p.bounds i.val).1
  have hr := (p.bounds i.val).2
  have hw' : ∀ m ≤ 4*N, w m ≤ Path.wait B.a J B.shift (m/4) + Causal.budget K :=
    fun m _ => Scale.window_nat_upper hw m
  have hy' (k : ℕ) (hk : k < Path.cut w N) :
      y (k+1) = (arcs h time x k).action B.β i (y k) := by
    rw [hy k hk, arcs_action h time x k hk i]
  have aux {u v : ℕ} (huv : u ≤ v) (hv : v ≤ Path.cut w N)
      (hff : Outside w K N i.val.1 u v) :
      Distortion (B.ξ * B.H J i.val.1) (pairSq (y u)) (pairSq (y v)) := by
    rw [Outside,max_eq_right huv,min_eq_left huv] at hff
    rcases hff with hb | hb
    · exact hu.past.transfer hμ hm hd hw' h hc hl hr ha.valid ha.jumps hy' huv hb
    · exact hu.future hμ hm hd hw' h hc hl hr ha.valid ha.means hy' hb huv hv
  rcases le_total s t with hst | hst
  · exact aux hst ht hf
  · exact (aux hst hs hf.symm).symm

theorem transfer (hu : Uniform B H Z V K J) (hw : Causal.Window K (B.base J) w)
    (ha : Observed H Z V h time x) (i : Mode N)
    (hy : ∀ k < Path.cut w N, y (k+1) = matrix h time x k i (y k))
    (hs : s ≤ Path.cut w N) (ht : t ≤ Path.cut w N)
    (hf : Outside w K N i.val.1 s t) :
    ‖y t‖ ≤ Real.exp (B.ξ * B.H J i.val.1) * ‖y s‖ ∧
      ‖y s‖ ≤ Real.exp (B.ξ * B.H J i.val.1) * ‖y t‖ := by
  have hb := pair_estimate (hu.distortion hw ha i hy hs ht hf)
  exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right (hu.absorb _) (norm_nonneg _)),
    hb.2.trans (mul_le_mul_of_nonneg_right (hu.absorb _) (norm_nonneg _))⟩

theorem move_le (hu : Uniform B H Z V K J) (hw : Causal.Window K (B.base J) w)
    (ha : Observed H Z V h time x) (i : Mode N)
    (hs : s ≤ Path.cut w N) (ht : t ≤ Path.cut w N)
    (hf : Outside w K N i.val.1 s t) (z : Pair) :
    ‖move (fun k => matrix h time x k i) s t z‖ ≤
      Real.exp (B.ξ * B.H J i.val.1) * ‖z‖ := by
  let A := fun k => matrix h time x k i
  have hh := (hu.transfer hw ha i (y := fun k => move A s k z)
    (fun _ _ => move_succ A _ _ z) hs ht hf).1
  rw [move_self] at hh
  exact hh

theorem opNorm_le (hu : Uniform B H Z V K J) (hw : Causal.Window K (B.base J) w)
    (ha : Observed H Z V h time x) (i : Mode N)
    (hs : s ≤ Path.cut w N) (ht : t ≤ Path.cut w N)
    (hf : Outside w K N i.val.1 s t) :
    ‖(move (fun k => matrix h time x k i) s t).toContinuousLinearMap‖ ≤
      Real.exp (B.ξ * B.H J i.val.1) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (hu.move_le hw ha i hs ht hf)

end Uniform

end Kirchhoff.Gevrey.MeanTransfer.Fixed

#print axioms Kirchhoff.Gevrey.MeanTransfer.Fixed.eventual_uniform
#print axioms Kirchhoff.Gevrey.MeanTransfer.Fixed.Uniform.transfer
#print axioms Kirchhoff.Gevrey.MeanTransfer.Fixed.Uniform.move_le
#print axioms Kirchhoff.Gevrey.MeanTransfer.Fixed.Uniform.opNorm_le
