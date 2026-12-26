module

public import Unified.ForecastReadings
public import Unified.ForecastModels
public import Unified.TrialModel

@[expose] public section

/-!
# Reading the physical prefix and the appended edge

On the common middle the model uses two passive readings but only
one energy. The earlier parameters are exactly those of the signed
path. The new parameters use the same truncated data as the common
prediction, including at elapsed index zero.
-/

noncomputable section
namespace Kirchhoff.Unified.Forecast.Start

open Cascade (Label)
open Cascade.Directions Stage Damping.Waits
open Damping.Extension (update)

variable {σ : Type} {p M K W : ℕ} [NeZero p] (c : Restore.Clock σ p (M+1))
    (g : Start) {a R α β μ A J E D r V η : ℝ} {loss : ℕ → ℝ}
    {q : Passive.Constants} {U : ℕ → ℝ} {q₀ : Parameter}
    {z : c.before.Path} {ε : ℕ → ℝ}

def history (β : ℝ) (ε : ℕ → ℝ) (z : c.before.Path) (l : Label) (s : ℕ) : Pair :=
  c.before.state β ε z s l

theorem stamp_old {e : Fin (M+1)} (he : e.val < M) (i : c.Time e) :
    c.stamp e i = c.before.stamp ⟨e.val,he⟩ i := by
  exact (c.stamp_eq e i).trans (c.before.stamp_eq ⟨e.val,he⟩ i).symm

theorem history_active (h : c.before.Matches z) (β : ℝ) (ε : ℕ → ℝ) (e : Fin M) :
    c.prefixValues (history c β ε z) e.castSucc = z.1 e := by
  funext i j
  unfold Restore.Clock.prefixValues
  rw [stamp_old c (e := e.castSucc) e.isLt i]
  exact c.before.state_active β ε h e i j

theorem history_small (h : c.before.Matches z) (hs : c.before.Small α z)
    (β : ℝ) (ε : ℕ → ℝ) (d : c.Slot) (u : d.Local c.N) (hu : d.index u ≤ c.center M) :
    ‖history c β ε z (c.slotLabel d) (d.index u)‖ ≤ cutoff α c.short (c.slotLabel d).1 := by
  by_cases hl : c.slotLabel d ∈ Restore.support M
  · have hslt : ∃ b : c.before.Slot, c.before.slotLabel b = c.slotLabel d ∧
        ∃ v : b.Local c.before.N, b.index v = d.index u := by
      cases hd : d.future with
      | false =>
        obtain ⟨b,hb,he⟩ := c.before.past_slot hl
          (by rw [(c.slotLabel_intro d hd).1]; omega)
        have hi := c.index_past d hd u
        rw [c.past_inner d hd] at hi
        refine ⟨b,he,b.index_surjective hu ?_⟩
        rw [hb,ite_eq_right Bool.false_ne_true,c.before.past_inner b hb,he]
        exact hi
      | true =>
        have hi := c.index_future d hd u
        rw [c.future_inner d hd] at hi
        have hd' := c.strict.le_iff_le.mp (hi.trans hu)
        obtain ⟨b,hb,he⟩ := c.before.future_slot (show Cascade.removeEdge (c.slotLabel d) < M from hd')
        refine ⟨b,he,b.index_surjective hu ?_⟩
        rw [hb,ite_eq_left rfl,c.before.future_inner b hb,he]
        exact hi
    obtain ⟨b,he,v,hv⟩ := hslt
    rw [history,← he,← hv,c.before.state_passive β ε h]
    exact hs b v
  · have hn : c.slotLabel d ≠ c.before.omitted (d.index u) := c.slot_ne_low d u
    rw [history,Restore.Clock.state,Restore.sectionPair_other hn,Restore.Clock.chart,
      c.before.read_off _ hl]
    change ‖(0:Pair)‖ ≤ _
    rw [norm_zero]
    exact (Real.exp_pos _).le

theorem forecast_splice (hb : g.b.old = oldLabels K M) (hβ : g.b.β = β)
    (hE : z.2.2 = energyUpdate E loss c.before.N)
    (hε : ∀ e : Fin M, ∀ i : c.before.Time e, |ε (c.before.stamp e i)| = 1)
    (hm : ∀ e : Fin M, ∀ i : c.before.Time e,
      0 ≤ c.before.margin β z (c.before.stamp e i)) :
    Restore.Clock.forecast (c := c) β (g.samples c (history c β ε z) E loss) =
      c.spliceParam g (c.before.parameters β ε z) := by
  funext e i
  unfold Restore.Clock.forecast samples Restore.Clock.spliceParam
  by_cases he : e.val < M
  · rw [ite_eq_left he,dite_eq_left he,stamp_old c he i]
    exact prior_parameter c.before ⟨e.val,he⟩ i (hε ⟨e.val,he⟩ i) (hm ⟨e.val,he⟩ i) hE
  · rw [ite_eq_right he,dite_eq_right he,show Restore.passive (M+1) e.val = Restore.passive (M+1) M by
      rw [show e.val = M by omega],← hβ]
    exact g.param_eq hb _ _

theorem physical_models (hb : g.b.old = oldLabels K M)
    (ht : g.t = terminal c.before β ε z)
    (h : c.before.Matches z) (hs : c.before.Small α z)
    (hE : z.2.2 = energyUpdate E loss c.before.N)
    (hPred : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r V η (sizes α c.short))
    (hp : Allowed c.short c.long W c.out)
    (u : Passive.Uniform q a R α μ U c.short c.long K W)
    (φ : ∀ e : Fin (M+1), ℤ → Parameter → c.Axis e → Pair) (A J : ℝ) :
    Restore.Clock.Models (c := c)
      (c.forecastBox g (history c β ε z) φ a R α μ A J E U K loss)
      (g.samples c (history c β ε z) E loss) α K := by
  refine g.models c _ _ _ hb ?_ ?_ ?_ ?_ rfl rfl
  · intro l _
    rw [ht]
    rfl
  · rw [ht,terminal,c.before.energyAt_eq z le_rfl,hE]
    rfl
  · intro e he i l hl
    rw [stamp_old c he i]
    exact prior_small c.before h hs β ε ⟨e.val,he⟩ i l hl
  · exact fun d v => g.centerZ_size c _ hPred hp u d v
      (fun hv => history_small c h hs β ε d v hv.le)

theorem parameters_mem {Q : Set Parameter}
    {oldQ : Bootstrap.Parameters c.before.m Parameter}
    (h₀ : ∀ e i, oldQ e i ∈ Q)
    (hPred : Prediction g.b g.P g.Q g.z (incoming c.short c.long M) W
      (incoming c.short c.long (M+1)) q₀ D r V η (sizes α c.short))
    (hp : Allowed c.short c.long W c.out)
    (hq : ∀ x, ‖x - q₀‖ ≤ η → x ∈ Q)
    (e : Fin (M+1)) (i : c.Time e) : c.spliceParam g oldQ e i ∈ Q := by
  unfold Restore.Clock.spliceParam
  by_cases he : e.val < M
  · rw [dite_eq_left he]
    exact h₀ _ _
  · rw [dite_eq_right he]
    have hj := c.stamp_le e i
    change c.stamp e i ≤ middle c.short c.long c.out (M+1) at hj
    rw [middle_succ,edgeSteps] at hj
    exact hq _ (hPred.paths.near _ (Finset.mem_Icc.mpr (hp M)) _
      (Nat.sub_le_iff_le_add'.mpr hj))

open Cascade.UniformInverse (first last)

theorem change (ht : g.t = terminal c.before β ε z)
    (hε : |ε c.before.N| = 1) (hm : 0 ≤ c.before.margin β z c.before.N)
    (hjump : ‖view g.b g.z - parameter (incomingPassive M) β g.t‖ ≤ η * delta α c.short K M)
    (e : Fin (M+1)) (he : M = e.val + 1) :
    let q := c.spliceParam g (c.before.parameters β ε z)
    dist (q (Fin.last M) (first _ _)) (q e (last _ _)) ≤ η * delta α c.short K M := by
  intro q
  let u : Fin M := ⟨e.val,by omega⟩
  have hi : q (Fin.last M) (first _ _) = view g.b g.z := by
    unfold q Restore.Clock.spliceParam
    rw [dite_eq_right (by simp),c.stamp_first,Fin.val_last,Nat.sub_self]
    change view _ (trajectory _ _ _ _ _ 0) = _
    rw [trajectory_zero]
  have hj : q e (last _ _) = parameter (incomingPassive M) β g.t := by
    rw [ht,← terminal_parameter c.before u he.symm hε hm]
    exact c.param_before g _ u _
  rw [hi,hj,dist_eq_norm]
  exact hjump

end Kirchhoff.Unified.Forecast.Start
