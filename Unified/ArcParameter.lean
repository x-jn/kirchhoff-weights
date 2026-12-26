module

public import Unified.ArcMain

@[expose] public section

/-!
# The active parameter on a compact box

The sharper input estimate has no inverse-clock term. A closed
parameter ball can be fixed before the scale is chosen. The bound
for the two ideal operators holds also on its boundary.
-/

noncomputable section

namespace Damping.Arcs

open Kirchhoff

variable {ι : Type*} {B A : Finset ι} {β E E' r δ : ℝ}
  {W : ι → ℝ} {P Q : ι → ℝ → ℝ} {i : A} {z b : Modal.Mark.Chart ↥A}

theorem Near.parameter_error (h : Near B A W P Q E E' r δ i z b)
    (hW : ∀ j ∈ B, 1 ≤ W j) (hβ : 0 ≤ β) (hδ : δ ≤ 1) :
    ‖entryParameter B β E' P Q - (β,E)‖ ≤
      |E'-E| + (β+2) * quadratic B W P Q := by
  let D := quadratic B W P Q
  have hs := quadratic_mass hW P Q
  have hX := mass_nonneg B P 0
  have hV := mass_nonneg B Q 0
  have hx : mass B P 0 ≤ D := (le_add_of_nonneg_right hV).trans hs
  have hv : mass B Q 0 ≤ D := (le_add_of_nonneg_left hX).trans hs
  have hd : D ≤ 1 := (h.quadratic_le hW hδ).trans hδ
  have hp : |potential β (mass B P 0)| ≤ (β+1)*D := by
    have hh := potential_change hβ hX (le_refl 0) (add_le_add le_rfl (hx.trans hd))
      (add_le_add le_rfl zero_le_one) (by simpa [abs_of_nonneg hX] using hx :
        |mass B P 0 - 0| ≤ D)
    simpa [potential] using hh
  apply amp_le
  · change |β + mass B P 0 - β| ≤ _
    rw [add_sub_cancel_left, abs_of_nonneg hX]
    exact hx.trans ((le_mul_of_one_le_left (hX.trans hx) (by linarith only [hβ] :
      1 ≤ β+2)).trans (le_add_of_nonneg_left (abs_nonneg _)))

  · change |E' - mass B Q 0 - potential β (mass B P 0) - E| ≤ _
    rw [show E' - mass B Q 0 - potential β (mass B P 0) - E =
      E'-E-mass B Q 0-potential β (mass B P 0) by ring]
    have hv' : |mass B Q 0| ≤ D := by rwa [abs_of_nonneg hV]
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add le_rfl hv')) hp).trans_eq (by unfold D; ring))

end Damping.Arcs

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Set

variable {a R β E E' H T m V t₀ t₁ K L d₀ u C ϵ δ : ℝ}
  {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ}

theorem compact_arcs (hf : Stage.Family a 𝒰 𝒮 ℋ) (L : ℝ)
    (hβ : 0 < β) (hβH : β < H) (hi : 1 < H * β)
    (hE : 0 ≤ E) (hEH : E < H)
    (hm : 0 < m) (hV : 0 < V) (ht : 0 < t₀) (hT : t₁ < T)
    (hK : 1 ≤ K) (hd : 0 < d₀) :
    ∃ u > (0:ℝ), ∃ b ∈ Ioc 0 d₀, ∃ C ≥ 1, ∃ ϵ > (0:ℝ), ∃ δ₀ > (0:ℝ),
      ∀ δ ∈ Ioc 0 δ₀, (β+3)*δ ≤ b/2 ∧ ∃ R₀ ≥ (1:ℝ), ∀ R ≥ R₀,
        Ready a R β E H T m V t₀ t₁ K L b u C ϵ δ (𝒰 R) (𝒮 R) (ℋ R) := by
  obtain ⟨u,hu,b,hb,C,hC,ϵ,hϵ,δ₀,hδ,h⟩ := arcs hf L hβ hβH hi hE hEH hm hV ht hT hK hd
  have ha : 0 < β+3 := by positivity
  refine ⟨u,hu,b,hb,C,hC,ϵ,hϵ,min δ₀ (b/2/(β+3)),
    lt_min hδ (div_pos (half_pos hb.1) ha),?_⟩
  intro δ hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs.2
  exact ⟨(le_div_iff₀' ha).mp h₂,h _ ⟨hs.1,h₁⟩⟩

variable {ι : Type*} [DecidableEq ι] {B A : Finset ι} {r σ τ κ ν c : ℝ}
  {W F ρ d η : ι → ℝ} {P Q f g : ι → ℝ → ℝ}
  {i l : A} {z b : Modal.Mark.Chart ↥A}

theorem Uniform.closed (h : Uniform β E H T m ν u c K C δ)
    (p : Input B A β E E' H T m ν u c δ r σ τ κ W F ρ d η P Q f g i l z b)
    (hd : (β+3)*δ ≤ d₀/2) :
    entryParameter B β E' P Q ∈ Metric.closedBall (β,E) (d₀/2) := by
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (p.near.parameter p.band.lower p.band.window.beta.le h.radius.one).trans hd

theorem Box.closed_transfer (h : Box β E H T m V t₀ t₁ K d₀ u C ϵ δ)
    (p : Band B A β H T r W F ρ d η)
    {J : ℝ × ℝ → Modal.Mark.Chart ↥A} {D : ℝ × ℝ → ℝ}
    {X Z : ℝ × ℝ → ι → ℝ → ℝ}
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D X Z)
    (q : ℝ × ℝ) (hq : q ∈ Metric.closedBall (β,E) (d₀/2))
    (q' : ℝ × ℝ) (hq' : q' ∈ Metric.closedBall (β,E) (d₀/2)) (R : ℝ) :
    ‖Rop 0 (curve A q.1 T (X q)) R (D q) -
      Rop 0 (curve A q'.1 T (X q')) R (D q')‖ ≤ C * |R| * ‖q-q'‖ := by
  have hd : 0 < d₀ := by
    simpa only [Metric.mem_ball,dist_self] using h.center p.window.beta
  have hb : Metric.closedBall (β,E) (d₀/2) ⊆ Metric.ball (β,E) d₀ :=
    Metric.closedBall_subset_ball (half_lt_self hd)
  exact h.passive p o q (hb hq) q' (hb hq') R

end Kirchhoff.Unified.Arc
