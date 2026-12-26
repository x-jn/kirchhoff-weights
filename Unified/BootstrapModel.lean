module

public import Unified.BootstrapShift
public import Unified.StageSmall
public import Unified.RestoreRoles

@[expose] public section

/-!
# Parameters of a simultaneous trial and its two-sided model

Each passive reading uses its own label set. The energy index is shared.
The passive center at a shared time need agree only for old labels.
A recent label may have a different model value on each side.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Damping.Waits
open Bootstrap (Parameters ShiftReady PairsNear)

variable {σ : Type} {p M K : ℕ} [NeZero p]

def forecast {c : Clock σ p M} (β : ℝ) (X : Parameters c.m (Forecast.State Label)) :
    Parameters c.m (ℝ × ℝ) :=
  fun e i => Forecast.parameter (passive M e.val) β (X e i)

variable {c : Clock σ p (M+1)}
    {a R β α C : ℝ} {U : ℕ → ℝ} {ε : ℕ → ℝ}
    {B : c.Box} {t : B.box}

/-- The active coordinates in the model states are immaterial here. -/
def Models (B : c.Box) (X : Parameters c.m (Forecast.State Label)) (α : ℝ) (K : ℕ) : Prop :=
  (∀ e (i : c.Time e), (X e i).energy =
    B.E₀ ⟨c.stamp e i,Nat.lt_succ_of_le (c.stamp_le e i)⟩) ∧
  ∀ e (i : c.Time e), ∀ l ∈ passive (M+1) e.val,
    ‖(X e i).z l‖ ≤ cutoff α c.short l.1 ∧
    (l.1 + K + 3 ≤ M/4 → ∀ (b : c.Slot) (u : b.Local c.N), c.slotLabel b = l →
      b.index u = c.stamp e i → (X e i).z l = B.Z₀ b u)

variable {X : Parameters c.m (Forecast.State Label)}

/-- This comparison holds on the trial box before the square root
for the omitted velocity is known to be real. -/
theorem Models.chart_shift
    (hx : Models (c := c) B X α K)
    (hr : Ready a R α U c.short c.long K)
    (hq : ∀ l, 2 * cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (h : ShiftReady a R α β U c.short c.long)
    (hmatch : c.Matches t.val)
    (hrad : ∀ b u, B.rad b u = cutoff α c.short (c.slotLabel b).1)
    (hstep : ∀ b u, B.step b u = Real.sqrt (cutoff α c.short (c.slotLabel b).1) *
      weight a R α U c.short c.long c.out K M (b.index u))
    (he : ∀ n, B.energyRad n ≤ C * weight a R α U c.short c.long c.out K M n.val)
    (e : Fin (M+1)) (i : c.Time e) :
    dist (forecast (c := c) β X e i)
      (Forecast.parameter (passive (M+1) e.val) β
        ⟨c.chart t.val (c.stamp e i),c.energyAt t.val (c.stamp e i)⟩) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * (C+1) := by
  let w := weight a R α U c.short c.long c.out K M
  let s := c.stamp e i
  let y : Forecast.State Label := ⟨c.chart t.val s,c.energyAt t.val s⟩
  have hp : PairsNear (passive (M+1) e.val) Prod.fst α c.short (X e i) y (w s) := by
    refine ⟨passive_card _,?_⟩
    intro l hl
    obtain ⟨b,u,hb,hu⟩ := c.passive_at e i hl
    obtain ⟨hs,hv⟩ := hx.2 e i l hl
    have hy : y.z l = t.val.2.1 b u := by
      change c.read (c.stamp e i) l t.val = _
      rw [← hu,← hb,c.read_passive hmatch]
    have hb' : ‖y.z l‖ ≤ cutoff α c.short l.1 := by
      rw [hy,← hb]
      exact (t.property.2.2.1.1 b u).trans_eq (hrad b u)
    refine ⟨hs,hb',?_⟩
    by_cases ho : l.1+K+3 ≤ M/4
    · rw [hv ho b u hb hu,hy,← hb,norm_sub_rev]
      exact (t.property.2.2.1.2.1 b u).trans_eq (by rw [hstep,hu])
    exact hr.recent_change (hq l.1) (M := M) (by omega) hs hb' c.out _
  apply h.shift (hr.weight_pos ..).le _ hp
  change |(X e i).energy - c.energyAt t.val (c.stamp e i)| ≤ _
  rw [hx.1,c.energyAt_eq _ (c.stamp_le e i),abs_sub_comm,← Real.norm_eq_abs]
  exact (t.property.2.2.2.1 _).trans (he _)

theorem Models.shift
    (hx : Models (c := c) B X α K)
    (hr : Ready a R α U c.short c.long K)
    (hq : ∀ l, 2 * cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (h : ShiftReady a R α β U c.short c.long)
    (hmatch : c.Matches t.val)
    (hrad : ∀ b u, B.rad b u = cutoff α c.short (c.slotLabel b).1)
    (hstep : ∀ b u, B.step b u = Real.sqrt (cutoff α c.short (c.slotLabel b).1) *
      weight a R α U c.short c.long c.out K M (b.index u))
    (he : ∀ n, B.energyRad n ≤ C * weight a R α U c.short c.long c.out K M n.val)
    (e : Fin (M+1)) (i : c.Time e)
    (hε : |ε (c.stamp e i)| = 1) (hm : 0 ≤ c.margin β t.val (c.stamp e i)) :
    dist (forecast (c := c) β X e i) (c.parameters β ε t.val e i) ≤
      weight a R α U c.short c.long c.out K M (c.stamp e i) * (C+1) := by
  rw [c.parameters_chart e i hε hm]
  exact hx.chart_shift hr hq h hmatch hrad hstep he e i

end Kirchhoff.Unified.Stage.Restore.Clock
