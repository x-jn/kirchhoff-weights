module

public import Unified.ArcBox
public import Unified.ArcPhysical
public import Unified.ArcSlots

@[expose] public section

/-!
# Finite arcs in physical generation units

For a fixed family of schedules, arcs chooses the chart and
parameter neighborhoods before the scale threshold. The latter
works simultaneously over all finite supports and all generations.
The prescribed family of undamped references enters only at
Ready.solve, and the full physical equations retain the actual
frequencies and damping rates.

The two-state estimate can use Ready.input for the two data sets
and Uniform.compare_union. The measured derivative is Uniform.slots.
-/

noncomputable section

namespace Kirchhoff.Unified.Arc

open Damping.Arcs Damping.Waits Filter Set
open Damping.Transfer.Modal (relative decay weight cost fourth)

structure Ready (a R β E H T m V t₀ t₁ K L d₀ u C ϵ δ : ℝ) (U S W : ℕ → ℝ) : Prop where
  box : Box β E H T m V t₀ t₁ K d₀ u C ϵ δ
  scale : ScaleReady a R β L δ U S W

variable {a R β E E' H T m V t₀ t₁ K L d₀ u C ϵ δ : ℝ}
  {𝒰 𝒮 ℋ : ℝ → ℕ → ℝ} {U S W : ℕ → ℝ}

theorem arcs (hf : Stage.Family a 𝒰 𝒮 ℋ) (L : ℝ)
    (hβ : 0 < β) (hβH : β < H) (hi : 1 < H * β)
    (hE : 0 ≤ E) (hEH : E < H)
    (hm : 0 < m) (hV : 0 < V) (ht : 0 < t₀) (hT : t₁ < T)
    (hK : 1 ≤ K) (hd : 0 < d₀) :
    ∃ u > (0:ℝ), ∃ b ∈ Ioc 0 d₀, ∃ C ≥ 1, ∃ ϵ > (0:ℝ), ∃ δ₀ > (0:ℝ),
      ∀ δ ∈ Ioc 0 δ₀, ∃ R₀ ≥ (1:ℝ), ∀ R ≥ R₀,
        Ready a R β E H T m V t₀ t₁ K L b u C ϵ δ (𝒰 R) (𝒮 R) (ℋ R) := by
  obtain ⟨u,hu,b,hb,C,hC,ϵ,hϵ,δ₀,hδ,hb₀⟩ := finite_box hβ hβH hi hE hEH hm hV ht hT hK hd
  refine ⟨u,hu,b,hb,C,hC,ϵ,hϵ,δ₀,hδ,?_⟩
  intro δ hh
  obtain ⟨R₀,hR⟩ := eventually_atTop.1 (large_clocks hf hβ hh.1 L)
  exact ⟨max 1 R₀,le_max_left _ _,fun R h => ⟨hb₀ _ hh,hR R ((le_max_right _ _).trans h)⟩⟩

variable {ι : Type*} [DecidableEq ι]

structure Data (B A : Finset ι) (a R β E E' H Λ L δ : ℝ) (U S W : ℕ → ℝ)
    (gen : ι → ℕ) (ω η : ι → ℝ) (γ : ℝ → ℝ) (j : ℕ)
    (P Q : ι → ℝ → ℝ) (i : A) (z b : Modal.Mark.Chart ↥A) : Prop where
  rates : Damping.Transfer.Modal.Box a R β Λ L H U S W gen ω γ (B ∪ A) A j
  disjoint : Disjoint B A
  active : A.card ≤ 3
  cap : ∀ n ∈ A, |η n| ≤ Λ
  approximation : ∀ n ∈ A, |relative a R j ω n - η n| ≤ err U R a j
  energy : |E'-E| ≤ δ
  moment : fourth a R gen (B ∪ A) A P Q ≤ δ^2
  chart : ∀ n, n ≠ i → ‖z n - b n‖ ≤ δ

variable {B A : Finset ι} {Λ σ κ : ℝ} {gen : ι → ℕ} {ω η : ι → ℝ} {γ : ℝ → ℝ}
  {j : ℕ} {P Q : ι → ℝ → ℝ} {i l : A} {z b : Modal.Mark.Chart ↥A}
  {J : ℝ × ℝ → Modal.Mark.Chart ↥A} {D : ℝ × ℝ → ℝ}
  {F G : ℝ × ℝ → ι → ℝ → ℝ}

theorem Data.band (p : Data B A a R β E E' H Λ L δ U S W gen ω η γ j P Q i z b)
    (ht : 0 ≤ T) :
    Band B A β H T (err U R a j) (weight a R gen A) (cost a R gen A)
      (relative a R j ω) (decay a R β j ω γ) η :=
  physical_band p.rates p.disjoint p.active ht p.cap p.approximation

theorem Data.near (p : Data B A a R β E E' H Λ L δ U S W gen ω η γ j P Q i z b)
    (h : ScaleReady a R β L δ U S W) :
    Near B A (weight a R gen A) P Q E E' (err U R a j) δ i z b :=
  h.near p.disjoint p.energy p.moment p.chart j

theorem Ready.time (h : Ready a R β E H T m V t₀ t₁ K L d₀ u C ϵ δ U S W)
    (hβ : 0 < β) (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G) :
    0 ≤ T := by
  obtain ⟨ht,hs⟩ := (o.point _ (h.box.center hβ)).time
  have hw := h.box.choose.window
  linarith only [h.box.choose.lower,ht,hs,hw.width,hw.right]

theorem Ready.input (h : Ready a R β E H T m V t₀ t₁ K L d₀ u C ϵ δ U S W)
    (p : Data B A a R β E E' H Λ L δ U S W gen ω η γ j P Q i z (J (β,E)))
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G) :
    Input B A β E E' H T (m/2) (V/3) u (t₀/2) δ (err U R a j) σ (D (β,E)) κ
      (weight a R gen A) (cost a R gen A) (relative a R j ω) (decay a R β j ω γ)
      η P Q (F (β,E)) (G (β,E)) i l z (J (β,E)) :=
  h.box.choose.input (p.band (h.time p.rates.beta o)) (p.near h.scale)
    (o.point _ (h.box.center p.rates.beta))

theorem Ready.solve (h : Ready a R β E H T m V t₀ t₁ K L d₀ u C ϵ δ U S W)
    (p : Data B A a R β E E' H Λ L δ U S W gen ω η γ j P Q i z (J (β,E)))
    (o : Continued A β E T m V t₀ t₁ K d₀ σ κ η i l J D F G) :
    let q := entryParameter B β E' P Q
    ∃ x v y w Y V' t s S',
      Solution B A β E E' H T (m/2) (V/3) u C (err U R a j) σ (D (β,E)) κ d₀
        (weight a R gen A) (cost a R gen A) (relative a R j ω) (decay a R β j ω γ)
        η P Q x v y w Y V' (F q) (G q) i l z (J q) t s S' (D q) :=
  h.box.solve (p.band (h.time p.rates.beta o)) o (p.near h.scale)

theorem Ready.passive (h : Ready a R β E H T m V t₀ t₁ K L d₀ u C ϵ δ U S W)
    (p : Data B A a R β E E' H Λ L δ U S W gen ω η γ j P Q i z (J (β,E)))
    {x v y w Y V' : ι → ℝ → ℝ} {t s S' : ℝ}
    (hs : Solution B A β E E' H T (m/2) (V/3) u C (err U R a j) σ (D (β,E)) κ d₀
        (weight a R gen A) (cost a R gen A) (relative a R j ω) (decay a R β j ω γ)
        η P Q x v y w Y V' (F (entryParameter B β E' P Q)) (G (entryParameter B β E' P Q))
        i l z (J (entryParameter B β E' P Q)) t s S' (D (entryParameter B β E' P Q)))
    {d : ℝ} (hd : 0 ≤ d)
    (hz : ∀ n, n ≠ i → ‖z n - J (entryParameter B β E' P Q) n‖ ≤ d)
    (n : ι) (hn : n ∈ B ∪ A) :
    let q := entryParameter B β E' P Q
    let ρ := relative a R j ω n
    let k := Real.sqrt β * γ (ω n) / ω n
    let M := Rop k (curve (B ∪ A) β T x) ρ t
    M.det = 1 ∧ ‖M‖ ≤ C ∧ ‖M-1‖ ≤ C * ρ ∧
      ‖M - Rop 0 (curve A q.1 T (F q)) ρ (D q)‖ ≤
        C * ρ * (d + err U R a j) + C * decay a R β j ω γ n := by
  obtain ⟨_,hk,hb,he⟩ := h.scale.ratio p.rates hn
  have ht := hs.step.single.passive _ hk hb (relative a R j ω n)
  have hp := hs.passive d hd hz _ hk hb (relative a R j ω n)
  have hρ := p.rates.rel hn
  have h₀ := hs.step.stopped.actual.damp _ hn
  rw [abs_of_pos hρ] at ht
  rw [abs_of_pos hρ,← he,abs_of_nonneg h₀] at hp
  exact ⟨ht.1,ht.2.1,ht.2.2,hp⟩

end Kirchhoff.Unified.Arc
