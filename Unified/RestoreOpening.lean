module

public import Unified.RestoreGates
public import Unified.BootstrapEstimate
public import Unified.BootstrapModel
public import Unified.SelectScale

@[expose] public section

/-!
# Entering the uniform neighborhood of the signed nominal arc

The model is allowed to follow a varying parameter on every step.
Only a fixed small neighborhood of the nominal parameter is needed
for the initial crossing argument. The energy of that model is read
from the same two parameters and the passive coordinates.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore

open Cascade Damping.Waits Filter
open Damping.Transfer.Modal (relative)
open Damping.Arcs (Radius)

variable {a R α β E ψ b C T u m J G D L f g κ : ℝ} {U S H : ℕ → ℝ}

theorem uniform_radius (β T : ℝ) (hE : E < C) (hb : 0 < b) (hu : 0 < u) (hm : 0 < m) :
    ∃ ψ > (0:ℝ), Radius β E b C T u m ψ := by
  obtain ⟨ψ,hψ,hr⟩ := Damping.Arcs.radius_exists β T hE hb hu hm
  exact ⟨ψ,hψ,hr ψ ⟨hψ,le_rfl⟩⟩

def openingGap (ψ L : ℝ) := ψ / (4*(1+L))

theorem openingGap_pos (hψ : 0 < ψ) (hL : 0 ≤ L) : 0 < openingGap ψ L := by
  unfold openingGap
  positivity

theorem openingGap_bound (hψ : 0 < ψ) (hL : 0 ≤ L) :
    openingGap ψ L ≤ ψ/4 ∧ L * openingGap ψ L ≤ ψ/4 := by
  have h : (1+L) * openingGap ψ L = ψ/4 := by
    have hp : 0 < 1+L := by positivity
    unfold openingGap
    field_simp
  have hp := openingGap_pos hψ hL
  constructor <;> linarith only [h,hp,mul_nonneg hL hp.le]

/-- A bound common to every support and every signed clock. J is
the trial radius, D the old model radius, G the energy multiplier. -/
structure Opening (a R α ψ J D G : ℝ) (U S H : ℕ → ℝ) : Prop where
  fourth : Fourth a R α ψ S
  mass : ∀ (B : Finset Label) (x v : Label → ℝ → ℝ),
    Bootstrap.PassiveSmall B Prod.fst α S x v 0 →
      Bootstrap.PhaseMoment B Prod.fst a R 0 x v 0 ≤ ψ/8
  rate : total a R U H ≤ ψ
  trial : 2 * total a R U H * J ≤ ψ/4
  model : total a R U H * D ≤ ψ/4
  energy : G * (2 * total a R U H) ≤ ψ/4

theorem opening_eventually {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} (h : Stage.Family a 𝒰 𝒮 ℋ)
    (hα : 0 < α) (hψ : 0 < ψ) (J D G : ℝ) :
    ∀ᶠ R in atTop, Opening a R α ψ J D G (𝒰 R) (𝒮 R) (ℋ R) := by
  have h₁ := (h.total_tendsto.const_mul 2).mul_const J
  have h₂ := h.total_tendsto.mul_const D
  have h₃ := (h.total_tendsto.const_mul 2).const_mul G
  rw [mul_zero,zero_mul] at h₁
  rw [zero_mul] at h₂
  rw [mul_zero,mul_zero] at h₃
  have h₄ : 0 < ψ / 4 := by positivity
  have h₈ : 0 < ψ / 8 := by positivity
  filter_upwards [fourth_eventually h hα hψ, Bootstrap.moments (ι := Label) h hα 0 h₈,
    h.total_tendsto.eventually_le_const hψ,h₁.eventually_le_const h₄,
    h₂.eventually_le_const h₄,h₃.eventually_le_const h₄] with R hf hm hr ht hd he
  exact ⟨hf,fun B x v hs => hm B Prod.fst x v 0 hs,hr,ht,hd,he⟩

theorem relative_error {p : ℕ} [NeZero p] {z : Factors.Values p} {ω : Label → ℝ}
    (h : Schedule a R U S H) (hD : ∀ j, D ≤ U j)
    (hw : ∀ l, |ω l - R * Factors.Ω a f g z l| ≤ D) (n : ℕ) (l : Label) :
    |relative a R (n/4) ω l - Factors.localFreq a f g z n l| ≤ err U R a (n/4) :=
  (Select.local_error h.rpos h.apos hw n l).trans
    (div_le_div_of_nonneg_right (hD _) (Damping.Waits.freq_pos h.rpos h.apos _).le)

theorem relative_rounded {p : ℕ} [NeZero p] {z : Factors.Values p} {ω : Label → ℝ}
    (h : Schedule a R U S H)
    (hw : ∀ l, |ω l - R * Factors.Ω a f g z l| ≤ 1/2) (n : ℕ) (l : Label) :
    |relative a R (n/4) ω l - Factors.localFreq a f g z n l| ≤ err U R a (n/4) :=
  relative_error h (fun j => (show (1:ℝ)/2 ≤ 1 by norm_num).trans (h.one j)) hw n l

private theorem model_energy {B : Finset Label} {z : Forecast.State Label}
    (h : Opening a R α ψ J D G U S H) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hψ : ψ ≤ 1)
    (hz : ∀ l ∈ B, ‖z.z l‖ ≤ cutoff α S l.1)
    (hq : dist (Forecast.parameter B β z) (β,E) ≤ ψ/4) :
    |z.energy-E| ≤ 3*ψ/4 := by
  let x := fun l (_ : ℝ) => (z.z l).1
  let v := fun l (_ : ℝ) => (z.z l).2
  have hs := h.mass B x v ⟨passive_card B,hz⟩
  obtain ⟨hx,hv⟩ := Bootstrap.mass_le_zero_moment B Prod.fst a R x v 0
  let X := Forecast.component B Prod.fst z.z
  let V := Forecast.component B Prod.snd z.z
  have hX : X ≤ ψ/8 := hx.trans hs
  have hV : V ≤ ψ/8 := hv.trans hs
  have hx' : 0 ≤ X := Forecast.component_nonneg ..
  have hv' : 0 ≤ V := Forecast.component_nonneg ..
  have hx₁ : X^2 ≤ X := by rw [sq]; exact mul_le_of_le_one_right hx' (by linarith)
  have hb : β*X ≤ X := mul_le_of_le_one_left hx' hβ'
  rw [dist_eq_norm] at hq
  have he : |z.energy - V - (β*X + X^2/2) - E| ≤ ψ/4 :=
    (Damping.Arcs.le_amp_snd _ _).trans hq
  obtain ⟨hl,hu⟩ := abs_le.mp he
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hx',hv',hX,hV,hb,hx₁,sq_nonneg X,mul_nonneg hβ hx']

end Kirchhoff.Unified.Stage.Restore

namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.EdgeTypes Cascade.UniformInverse Weights.Inverse
open Damping.Waits Damping.Sparse
open Damping.Transfer.Modal (relative)
open Damping.Arcs (Radius)
open Bootstrap (Parameters Reference pureWeight evaluate Regular)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R α β E ψ J D G L b C A L₀ : ℝ} {U ε T τ u m : ℕ → ℝ}
    {B : c.Box} {X : Parameters c.m (Forecast.State Label)}
    {P : Reference c.m S (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    {q : Parameters c.m (ℝ × ℝ)} {Y₀ : c.State}

theorem locate_node (c : Clock σ p (M+1)) {s : ℕ} (hs : s ≤ c.N) :
    ∃ (e : Fin (M+1)) (i : c.Time e), c.stamp e i = s := by
  rcases hs.eq_or_lt with he | ht
  · exact ⟨Fin.last M,last _ _,(c.stamp_last (Fin.last M)).trans he.symm⟩
  obtain ⟨e,i,_,h,_⟩ := c.locate ht
  exact ⟨e,i,h⟩

theorem trial_energy_near (he : ∀ n, |B.E₀ n-E| + B.energyRad n ≤ ψ)
    (t : B.box) (s : ℕ) : |c.energyAt t.val s-E| ≤ ψ := by
  let n : Fin (c.N+1) := ⟨min s c.N, by omega⟩
  have hb := t.property.2.2.2.1 n
  rw [Real.norm_eq_abs] at hb
  exact (abs_sub_le _ (B.E₀ n) _).trans ((add_le_add hb le_rfl).trans
    ((add_comm _ _).trans_le (he n)))

/-- Each comparison uses the energy of its own model reading,
which has a common index on the two sides of a middle. -/
theorem Models.energy_box
    (h : Models (c := c) B X α K)
    (ho : Opening a R α ψ J D G U c.short c.long)
    (hr : Ready a R α U c.short c.long K) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hψ : ψ ≤ 1) (hG : 0 ≤ G)
    (hrad : ∀ n, B.energyRad n ≤ G * weight a R α U c.short c.long c.out K M n.val)
    (hq : ∀ e i, dist (forecast (c := c) β X e i) (β,E) ≤ ψ/4)
    (k : Fin (c.N+1)) : |B.E₀ k-E| + B.energyRad k ≤ ψ := by
  obtain ⟨e,i,hi⟩ := c.locate_node (Nat.le_of_lt_succ k.isLt)
  let n : Fin (c.N+1) := ⟨c.stamp e i,Nat.lt_succ_of_le (c.stamp_le e i)⟩
  have hX : |(X e i).energy-E| ≤ 3*ψ/4 :=
    model_energy (B := passive (M+1) e.val) (z := X e i) ho hβ hβ' hψ
      (fun l hl => (h.2 e i l hl).1) (hq e i)
  have ht : B.energyRad n ≤ ψ/4 := by
    have hw := (hr.weight_le (p := c.out) (M := M) (s := n.val) (c.stamp_le e i)).trans
      (mul_le_mul_of_nonneg_left (hr.err_le _) (by norm_num : (0:ℝ) ≤ 2))
    exact (hrad n).trans ((mul_le_mul_of_nonneg_left hw hG).trans ho.energy)
  rw [h.1 e i] at hX
  rw [← show n = k from Fin.ext hi]
  exact (add_le_add hX ht).trans_eq (by ring)

/-- The three contributions are the trial displacement, the pure
error on the old edges, and the motion of the reference parameters. -/
theorem active_near
    (ho : Opening a R α ψ J D G U c.short c.long)
    (hr : Ready a R α U c.short c.long K) (hψ : 0 < ψ)
    (hJ : 0 ≤ J) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hα : B.α = α) (hj : B.radius = J)
    (hw : ∀ e (i : c.Time e), B.w e i.val =
      weight a R α U c.short c.long c.out K M (c.stamp e i))
    (hmodel : NodeBound c.m I α (pureWeight c.m a R U c.short c.long c.out)
      (B.Y₀ - evaluate P q) D)
    (hreg : Regular P I α L Q) (hQ : (β,E) ∈ Q) (hq : ∀ e i, q e i ∈ Q)
    (hd : ∀ e i, dist (q e i) (β,E) ≤ openingGap ψ L)
    (hn : ∀ e i, P e i (β,E) = Y₀ e i)
    (t : B.box) (e : Fin (M+1)) (i : c.Time e) :
    ‖t.val.1 e i - Y₀ e i‖ ≤ ψ := by
  apply (pi_norm_le_iff_of_nonneg hψ.le).mpr
  intro j
  let v := Profile.weight α (Wiring.external I (c.m.kind e)) i.val j
  have hv : v ≤ 1 := Profile.weight_le hr.alpha.le ..
  have hj₀ := t.property.1 e i j
  rw [width,hα,hj,hw e i] at hj₀
  have hu := (hr.weight_le (p := c.out) (M := M) (s := c.stamp e i) (c.stamp_le e i)).trans
    (mul_le_mul_of_nonneg_left (hr.err_le _) (by norm_num : (0:ℝ) ≤ 2))
  have ht : ‖t.val.1 e i j - B.Y₀ e i j‖ ≤ ψ/4 :=
    hj₀.trans ((mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (hr.weight_pos ..).le hv).trans hu) hJ).trans ho.trial)
  have hm : ‖B.Y₀ e i j - P e i (q e i) j‖ ≤ ψ/4 :=
    (hmodel e i j).trans ((mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (hr.radius_pos ..).le hv).trans (hr.err_le _)) hD).trans ho.model)
  have hp : ‖P e i (q e i) j - P e i (β,E) j‖ ≤ ψ/4 :=
    (hreg e i j _ (hq e i) _ hQ).trans ((mul_le_mul (mul_le_of_le_one_left hL hv)
      (hd e i) dist_nonneg hL).trans (openingGap_bound hψ hL).2)
  rw [Pi.sub_apply,← hn e i]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B.Y₀ e i j) _).trans ?_
  refine (add_le_add ht ((norm_sub_le_norm_sub_add_norm_sub _ (P e i (q e i) j) _).trans
    (add_le_add hm hp))).trans ?_
  linarith only [hψ]

variable {ω : Label → ℝ} {γ : ℝ → ℝ} {η : ℕ → Label → ℝ}
    {T₀ u₀ m₀ : ℝ} {z : c.Path}

/-- The final chart has no outgoing step. Its passive weight and
spectral bounds are identical to those of the flight on the same
edge, so that flight supplies a comparison band for the final root. -/
theorem Nominal.margin_at
    (h : c.Nominal β E b C η ε (fun _ => T₀) τ (fun _ => u₀) (fun _ => m₀) Y₀)
    (hf : FrequencyBox a R β A L₀ C ω γ U c.short c.long)
    (ha : ∀ n l, l ∈ activeAt n → |relative a R (n/4) ω l - η n l| ≤ err U R a (n/4))
    (hE : 0 ≤ E) (hb : 0 < b) (hr : Radius β E b C T₀ u₀ m₀ ψ)
    (hψ : total a R U c.long ≤ ψ) (h₄ : Fourth a R α ψ c.short)
    (hz : c.Matches z) (hs : c.Small α z) (e : Fin (M+1)) (i : c.Time e)
    (hε : |ε (c.stamp e i)| = 1)
    (he : |c.energyAt z (c.stamp e i) - E| ≤ ψ)
    (hx : ‖z.1 e i - Y₀ e i‖ ≤ ψ)
    (hbase : 2*b^2 ≤ Modal.Mark.margin β E 0 0 (c.inputAxis e i)
      (ActiveSlots.pad (c.retainActive e i) (Y₀ e i))) :
    b^2/2 ≤ c.margin β z (c.stamp e i) := by
  let i₀ : c.Time e := ⟨0,by omega,by omega⟩
  let i₁ : c.Time e := ⟨1,by omega,by omega⟩
  obtain ⟨_,_,href⟩ := h e i₀ i₁ rfl
  have hband := physical_band hf e.isLt href.ideal (ha _)
  have hn := near_input h₄ hz hs β ε e i (Y₀ e i)
    (((hf.boxes (M+1) e.val).schedule.err_le _).trans hψ) he hx
  have hg := hn.slice hband hε hE hb hr
  have room := hn.room hband hr
  have hm := Damping.Arcs.margin_positive (a := c.activeChart z e i) (by simpa using hband.card)
    hband.window.beta.le hE room.positive.le room.one hbase room.root
    (fun l hl => (hn.active l hl).trans (by linarith only [hr.pos]))
  exact (hg.available hband hm).trans_eq (c.margin_input β ε z e i).symm

theorem Nominal.open_trials
    (h : c.Nominal β E b C η ε (fun _ => T₀) τ (fun _ => u₀) (fun _ => m₀) Y₀)
    (hbase : ∀ e (i : c.Time e), 2*b^2 ≤ Modal.Mark.margin β E 0 0 (c.inputAxis e i)
      (ActiveSlots.pad (c.retainActive e i) (Y₀ e i)))
    (hf : FrequencyBox a R β A L₀ C ω γ U c.short c.long)
    (ha : ∀ n l, l ∈ activeAt n → |relative a R (n/4) ω l - η n l| ≤ err U R a (n/4))
    (hε : ∀ s ≤ c.N, |ε s| = 1) (hE : 0 ≤ E) (hb : 0 < b)
    (hrad : Radius β E b C T₀ u₀ m₀ ψ)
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
    ∃ Y : B.box → Run,
      c.Paired a R β C E ω (dragOf β ω γ) η U ε (fun _ => T₀) τ (fun _ => u₀) (fun _ => m₀)
        (fun t : B.box => t.val) Y ∧
      (∀ t : B.box, ∀ s ≤ c.N, 0 < c.margin β t.val s) ∧
      (∀ n, B.E₀ n + B.energyRad n ≤ C) ∧
      ∀ t : B.box, ∀ s ≤ c.N, b^2/2 ≤ c.margin β t.val s := by
  have hp := hrad.pos
  have hf₀ := hf.boxes (M+1) 0
  have henergy := hread.energy_box ho hr hf₀.beta.le hf₀.upper hrad.one hG hcost
    (fun e i => (hd e i).trans (openingGap_bound hp hL).1)
  have hx := active_near ho hr hp hJ hD hL hα hj hw hmodel hreg hQ hq hd hn
  have hmatch := c.matches_box hanchor
  have hs (t : B.box) : c.Small α t.val := c.small_box t hcap
  obtain ⟨Y,hY⟩ := h.paired (z := fun t : B.box => t.val)
    hf ho.fourth ha (fun _ hl => hε _ hl.le) hE hb (fun _ _ => hrad) ho.rate
    hmatch hs (fun t s _ => trial_energy_near henergy t s) hx
  have hroot : ∀ t : B.box, ∀ s ≤ c.N, b^2/2 ≤ c.margin β t.val s := by
    intro t s hle
    obtain ⟨e,i,rfl⟩ := c.locate_node hle
    exact h.margin_at hf ha hE hb hrad ho.rate ho.fourth (hmatch t) (hs t) e i (hε _ hle)
      (trial_energy_near henergy t _) (hx t e i) (hbase e i)
  refine ⟨Y,hY,fun t s hs => (half_pos (sq_pos_of_pos hb)).trans_le (hroot t s hs),?_,hroot⟩
  · intro n
    have hgap := (hrad.small 0 ⟨le_rfl,by positivity⟩).gap
    linarith only [hgap,henergy n,le_abs_self (B.E₀ n-E)]

end Kirchhoff.Unified.Stage.Restore.Clock
