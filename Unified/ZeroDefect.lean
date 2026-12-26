module

public import Unified.ZeroEndpoints
public import Weights.GlobalLimitDefectTrace

@[expose] public section

/-!
# Energy defects after accumulated damping loss

For a fixed solution, a strict deficit in the nonlinear energy of the
terminal Fourier coefficients is equivalent to loss of the strong
energy trace. The reference value includes the full dissipation up to T.
-/

noncomputable section
namespace Kirchhoff.Threshold.StringEndpoint

open Weights Set Filter MeasureTheory
open Damping.String (Solves positiveModes wave power Blowup)
open scoped Topology

variable {γ : ℝ → ℝ} {T G : ℝ} {p q : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

def remaining (γ : ℝ → ℝ) (T : ℝ) (u : ℝ → ℕ → ℝ) :=
  doubledEnergy (wave u) 0 - 4 * ∫ s in Ico 0 T, power γ (wave u) s

theorem balance (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) :
    IntegrableOn (power γ (wave u)) (Ico 0 T) ∧
    Tendsto (fun t => Defect.total (position u t) (positiveModes v t))
      (𝓝[<] T) (𝓝 (remaining γ T u)) := by
  obtain ⟨hi,hlim⟩ := hs.lifetime_balance ha hb hG hg hγ
  refine ⟨hi,hlim.congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht
  exact (total_eq hs ha hb ht).symm

theorem alternative (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) :
    IntegrableOn (power γ (wave u)) (Ico 0 T) ∧
    ∃ a b : ℕ → ℝ, (∀ n, Tendsto (fun t => position u t n) (𝓝[<] T) (𝓝 (a n))) ∧
      (∀ n, Tendsto (fun t => positiveModes v t n) (𝓝[<] T) (𝓝 (b n))) ∧
      Defect.Finite a b ∧
      ((Defect.total a b = remaining γ T u ∧
        Tendsto (fun t => ∑' n, energyDiff (wave u) t a b n) (𝓝[<] T) (𝓝 0)) ∨
       (Defect.total a b < remaining γ T u ∧
        ∃ c > 0, Escape.Escapes (𝓝[<] T) (position u) (positiveModes v) c)) := by
  obtain ⟨a,b,hx,hv⟩ := limits hs ha hb hG hg hγ
  obtain ⟨hi,hlim⟩ := balance hs ha hb hG hg hγ
  have hf : ∀ᶠ t in 𝓝[<] T, Defect.Finite (position u t) (positiveModes v t) := by
    filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht
    exact finite ha hb ht
  obtain ⟨hf',h⟩ := Defect.dichotomy hf hlim hx hv
  refine ⟨hi,a,b,hx,hv,hf',h.imp_left ?_⟩
  rintro ⟨he,ht⟩
  refine ⟨he,ht.congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t h
  apply tsum_congr
  intro n
  obtain ⟨h₁,h₂⟩ := hs.coefficients ha hb h n
  rw [energyDiff,h₁,h₂]
  rfl

theorem noTrace_iff_escape (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) :
    NoStrongTrace (wave u) T ↔
      ∃ c > 0, Escape.Escapes (𝓝[<] T) (position u) (positiveModes v) c := by
  constructor
  · intro hn
    obtain ⟨_,a,b,_,_,hf,h⟩ := alternative hs ha hb hG hg hγ
    exact (h.resolve_left fun hl => (hn a b (hf.1.add hf.2)).2 hl.2).2
  · rintro ⟨c,hc,he⟩
    exact (hs.terminal_of_escape ha hb hc he).1

theorem noTrace_iff_defect (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) :
    NoStrongTrace (wave u) T ↔ IntegrableOn (power γ (wave u)) (Ico 0 T) ∧
      ∃ a b : ℕ → ℝ, (∀ n, Tendsto (fun t => position u t n) (𝓝[<] T) (𝓝 (a n))) ∧
        (∀ n, Tendsto (fun t => positiveModes v t n) (𝓝[<] T) (𝓝 (b n))) ∧
        Defect.Finite a b ∧
        Defect.total a b + 4 * (∫ s in Ico 0 T, power γ (wave u) s) < doubledEnergy (wave u) 0 := by
  constructor
  · intro hn
    obtain ⟨hi,a,b,hx,hv,hf,h⟩ := alternative hs ha hb hG hg hγ
    refine ⟨hi,a,b,hx,hv,hf,lt_sub_iff_add_lt.mp ?_⟩
    exact (h.resolve_left fun hl => (hn a b (hf.1.add hf.2)).2 hl.2).1
  · rintro ⟨_,a,b,hx,hv,hf,hlt⟩
    apply (noTrace_iff_escape hs ha hb hG hg hγ).mpr
    refine Defect.escape_of_gap ?_ hf (balance hs ha hb hG hg hγ).2 hx hv
      (lt_sub_iff_add_lt.mpr hlt)
    filter_upwards [Ico_mem_nhdsLT hs.2.2.start.2] with t ht
    exact finite ha hb ht

theorem blowup_of_noTrace (hs : Solves γ (Ico 0 T) p q u v)
    (ha : RapidOn T (positiveModes u)) (hb : RapidOn T (positiveModes v))
    (hG : 0 ≤ G) (hg : ∀ n, |γ (freq n)| ≤ G * freq n)
    (hγ : ∀ n, 0 ≤ γ (freq n)) (hn : NoStrongTrace (wave u) T) : Blowup T u v := by
  obtain ⟨c,hc,he⟩ := (noTrace_iff_escape hs ha hb hG hg hγ).mp hn
  exact (hs.terminal_of_escape ha hb hc he).2

end Kirchhoff.Threshold.StringEndpoint

