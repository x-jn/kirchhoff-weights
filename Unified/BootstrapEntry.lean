module

public import Damping.ArcsStability
public import Unified.BootstrapModel
public import Unified.Trial

@[expose] public section

/-!
# Entry data for a physical shot against its model

Velocity at the source low mode is restored only on the actual side.
Equality of its sign with the reference and the reference speed bound
give the speed separation required by the energy comparison.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.Restore.Clock

open Cascade Cascade.UniformInverse Cascade.EdgeTypes Weights.Inverse Damping.Arcs Damping.Waits
open Bootstrap (Parameters ShiftReady)

variable {σ : Type} {p M K : ℕ} [NeZero p] {c : Clock σ p (M+1)}
    {a R β α μ J A E b m : ℝ} {U : ℕ → ℝ} {ω δ : Label → ℝ} {ε : ℕ → ℝ}
    {X : Parameters c.m (Forecast.State Label)}
    {Y : c.State} {Z : c.SideValues} {E₀ : Energy c.N}
    {t : (c.trial a R α μ A J E U K Y Z E₀).box} {r : Run}
    {e : Fin (M+1)} {i j : c.Time e} {y w : Label → ℝ → ℝ}

structure ModelInput (c : Clock σ p (M+1)) (e : Fin (M+1)) (i : c.Time e)
    (β b V J z m : ℝ) (r : Run) (y w : Label → ℝ → ℝ) : Prop where
  low : c.omitted (c.stamp e i) ∈ activeAt e.val
  position : r.x (c.stamp e i) (c.omitted (c.stamp e i)) 0 = 0
  speed : m ≤ |r.v (c.stamp e i) (c.omitted (c.stamp e i)) 0 + w (c.omitted (c.stamp e i)) 0|
  chart : ∀ l ∈ (activeAt e.val).erase (c.omitted (c.stamp e i)),
    deviation (r.x (c.stamp e i)) (r.v (c.stamp e i)) y w l ≤ J*z
  param : dist (parameter (support (M+1)) (passive (M+1) e.val) β
    (r.x (c.stamp e i)) (r.v (c.stamp e i)) 0) (b,energy (activeAt e.val) b y w 0) ≤ z*V

theorem Models.entry
    (hx : Models (c := c) (c.trial a R α μ A J E U K Y Z E₀) X α K)
    (hr : Ready a R α U c.short c.long K) (hJ : 0 ≤ J)
    (hq : ∀ l, 2*cutoff α c.short l ^ ((1:ℝ)/4) ≤ 1)
    (h : ShiftReady a R α β U c.short c.long)
    (hl : c.Launched a R β ω δ ε t.val r)
    (hij : j.val = i.val+1) (hε : |ε (c.stamp e i)| = 1)
    (hm : 0 ≤ c.margin β t.val (c.stamp e i))
    (hy : ∀ k, Y e i k = (y (c.label e i k) 0,w (c.label e i k) 0))
    (hb : forecast (c := c) β X e i = (b,energy (activeAt e.val) b y w 0))
    (hw : m ≤ ε (c.stamp e i) * w (c.omitted (c.stamp e i)) 0) :
    c.ModelInput e i β b (energyCap a A μ + 1) J (c.trialWeight a R α U K (c.stamp e i)) m r y w := by
  let s := c.stamp e i
  let o := c.omitted s
  have hs : s < c.N := (c.stamp_lt hij).trans_le (c.strict.monotone e.isLt)
  have hmatch := c.matches_box c.trial_anchored t
  have ho : o ∈ activeAt e.val := by
    rw [show o = low (c.mark (c.stamp e i)) from rfl,c.mark_stamp]
    exact low_mem _ _
  have he := ((hl s hs).2 _ (active_subset e.isLt ho)).trans (c.state_low β ε t.val s)
  have hv : r.v s o 0 = ε s * Real.sqrt (c.margin β t.val s) := congrArg Prod.snd he
  refine ⟨ho,congrArg Prod.fst he,?_,?_,?_⟩
  · change m ≤ |r.v s o 0 + w o 0|
    have he' : |ε s| = 1 := hε
    rw [← one_mul |r.v s o 0 + w o 0|,← he',← abs_mul]
    refine le_trans ?_ (le_abs_self _)
    rw [mul_add,hv,← mul_assoc,← sq,← sq_abs,he',one_pow,one_mul]
    exact hw.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  · intro l hl'
    obtain ⟨hn,ha⟩ := Finset.mem_erase.mp hl'
    obtain ⟨k,rfl⟩ := c.label_covers e i ha hn
    have hz := ((hl s hs).2 _ (active_subset e.isLt ha)).trans
      (c.state_active β ε hmatch e i k)
    change ‖(r.x s (c.label e i k) 0,r.v s (c.label e i k) 0) -
      (y (c.label e i k) 0,w (c.label e i k) 0)‖ ≤ _
    rw [hz,← hy,mul_comm J]
    exact (t.property.1 e i k).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hr.weight_pos ..).le
        (Profile.weight_le hr.alpha.le _ _ _)) hJ)
  · rw [← c.parameter_eq_of_pairs (β := β) (z := t.val) (ε := ε) e i rfl (hl _ hs).2,
      ← hb,dist_comm]
    exact hx.shift (t := t) hr hq h hmatch (fun _ _ => rfl) (fun _ _ => rfl)
      (C := energyCap a A μ) (fun _ => le_rfl) e i hε hm

end Kirchhoff.Unified.Stage.Restore.Clock
