module

public import Unified.RestoreOpening
public import Unified.RestoreSlices

@[expose] public section

/-!
# Active inputs with the trial passive state held fixed

The same reference arc works for the actual chart and for the model
chart in every trial. Both estimates use the original center of the
trial box, so there is no assumption about passive agreement between
different edges.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.UniformInverse Weights.Inverse
open Damping.Waits Damping.Sparse
open Damping.Transfer.Modal (relative)
open Damping.Arcs (Radius)
open Bootstrap (Parameters Reference pureWeight evaluate Regular)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α β E ψ J D G L b C A L₀ : ℝ} {U ε τ : ℕ → ℝ}
    {B : c.Box} {X : Parameters c.m (Forecast.State Label)}
    {P : Reference c.m S (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    {q : Parameters c.m (ℝ × ℝ)} {Y₀ : c.State}

theorem model_near
    (ho : Opening a R α ψ J D G U c.short c.long)
    (hr : Ready a R α U c.short c.long K) (hψ : 0 < ψ)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hmodel : NodeBound c.m I α (pureWeight c.m a R U c.short c.long c.out)
      (B.Y₀ - evaluate P q) D)
    (hreg : Regular P I α L Q) (hQ : (β,E) ∈ Q) (hq : ∀ e i, q e i ∈ Q)
    (hd : ∀ e i, dist (q e i) (β,E) ≤ openingGap ψ L)
    (hn : ∀ e i, P e i (β,E) = Y₀ e i)
    (e : Fin (M+1)) (i : c.Time e) :
    ‖B.Y₀ e i - Y₀ e i‖ ≤ ψ := by
  apply (pi_norm_le_iff_of_nonneg hψ.le).mpr
  intro j
  let v := Profile.weight α (Wiring.external I (c.m.kind e)) i.val j
  have hv : v ≤ 1 := Profile.weight_le hr.alpha.le ..
  have hm : ‖B.Y₀ e i j - P e i (q e i) j‖ ≤ ψ/4 :=
    (hmodel e i j).trans ((mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (hr.radius_pos ..).le hv).trans (hr.err_le _)) hD).trans ho.model)
  have hp : ‖P e i (q e i) j - P e i (β,E) j‖ ≤ ψ/4 :=
    (hreg e i j _ (hq e i) _ hQ).trans ((mul_le_mul (mul_le_of_le_one_left hL hv)
      (hd e i) dist_nonneg hL).trans (openingGap_bound hψ hL).2)
  rw [Pi.sub_apply,← hn e i]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P e i (q e i) j) _).trans
    ((add_le_add hm hp).trans (by linarith only [hψ]))


variable {ω δ : Label → ℝ} {γ : ℝ → ℝ} {η : ℕ → Label → ℝ}
    {T u m d : ℝ}

structure BoxInputs (c : Clock σ p (M+1)) (a R α β E b C T u m d ψ : ℝ)
    (ω δ : Label → ℝ) (η : ℕ → Label → ℝ) (U ε τ : ℕ → ℝ)
    (B : c.Box) (Y₀ : c.State) : Prop where
  fourth : Fourth a R α ψ c.short
  energy : ∀ n, |B.E₀ n-E| + B.energyRad n ≤ ψ
  inputs : ∀ e (i j : c.Time e), j.val = i.val+1 →
    ∃ f g, ∀ t : B.box,
      c.TrialInput a R β E b C T u m d ψ ω δ η U ε τ t.val e i j
        (Y₀ e i) (t.val.1 e i) f g ∧
      c.TrialInput a R β E b C T u m d ψ ω δ η U ε τ t.val e i j
        (Y₀ e i) (B.Y₀ e i) f g

theorem BoxInputs.trial_energy
    (h : c.BoxInputs a R α β E b C T u m d ψ ω δ η U ε τ B Y₀)
    (t : B.box) (s : ℕ) : |c.energyAt t.val s - E| ≤ ψ :=
  trial_energy_near h.energy t s

theorem BoxInputs.model_energy
    (h : c.BoxInputs a R α β E b C T u m d ψ ω δ η U ε τ B Y₀)
    (t : B.box) (n : Fin (c.N+1)) : |B.E₀ n - E| ≤ ψ :=
  (le_add_of_nonneg_right ((norm_nonneg _).trans (t.property.2.2.2.1 n))).trans (h.energy n)

theorem Nominal.box_inputs
    (h : c.Nominal β E b C η ε (fun _ => T) τ (fun _ => u) (fun _ => m) Y₀)
    (hf : FrequencyBox a R β A L₀ C ω γ U c.short c.long)
    (ha : ∀ n l, l ∈ activeAt n → |relative a R (n/4) ω l - η n l| ≤ err U R a (n/4))
    (hε : ∀ s < c.N, |ε s| = 1) (hleft : ∀ s < c.N, d ≤ τ s - u)
    (hrad : Radius β E b C T u m ψ)
    (ho : Opening a R α ψ J D G U c.short c.long)
    (hr : Ready a R α U c.short c.long K)
    (hJ : 0 ≤ J) (hD : 0 ≤ D) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hanchor : B.Anchored) (hα : B.α = α) (hj : B.radius = J)
    (hw : ∀ e (i : c.Time e), B.w e i.val =
      weight a R α U c.short c.long c.out K M (c.stamp e i))
    (hcost : ∀ n, B.energyRad n ≤ G * weight a R α U c.short c.long c.out K M n.val)
    (hcap : ∀ v t, B.rad v t = cutoff α c.short (c.slotLabel v).1)
    (hread : Models (c := c) B X α K)
    (hmodel : NodeBound c.m I α (pureWeight c.m a R U c.short c.long c.out)
      (B.Y₀ - evaluate P (forecast (c := c) β X)) D)
    (hreg : Regular P I α L Q) (hQ : (β,E) ∈ Q)
    (hq : ∀ e i, forecast (c := c) β X e i ∈ Q)
    (hd : ∀ e i, dist (forecast (c := c) β X e i) (β,E) ≤ openingGap ψ L)
    (hn : ∀ e i, P e i (β,E) = Y₀ e i) :
    c.BoxInputs a R α β E b C T u m d ψ ω (dragOf β ω γ) η U ε τ B Y₀ := by
  have hp := hrad.pos
  have hf₀ := hf.boxes (M+1) 0
  have henergy := hread.energy_box ho hr hf₀.beta.le hf₀.upper hrad.one hG hcost
    (fun e i => (hd e i).trans (openingGap_bound hp hL).1)
  have hx := active_near ho hr hp hJ hD hL hα hj hw hmodel hreg hQ hq hd hn
  have hmatch := c.matches_box hanchor
  have hs (t : B.box) : c.Small α t.val := c.small_box t hcap
  have hmodel' := model_near (B := B) ho hr hp hD hL hmodel hreg hQ hq hd hn
  refine ⟨ho.fourth,henergy,?_⟩
  intro e i j hj
  obtain ⟨f,g,hfg⟩ := h.inputs hf ha hε hleft ho.rate ho.fourth hj
  refine ⟨f,g,?_⟩
  intro t
  have hs' := hfg t.val (hmatch t) (hs t) (trial_energy_near henergy t _)
  exact ⟨hs' _ (hx t e i), hs' _ (hmodel' e i)⟩

end Kirchhoff.Unified.Stage.Restore.Clock
