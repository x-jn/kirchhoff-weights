module

public import Unified.ZeroDefect
public import Unified.ZeroTrace
public import Unified.Criterion
public import Damping.SineTerminal

@[expose] public section

/-!
# One terminal condition for weighted strings

For an all-weights solution, loss of the strong trace gives both the
spatial equation and all higher limits at the same endpoint. At zero
damping this yields a spectral test equivalent to the undamped physical
claim with every domain, weight and limit retained.
-/

noncomputable section
namespace Kirchhoff.Threshold.StringEndpoint

open Weights Set Filter MeasureTheory
open Damping.String (Solves positiveModes wave SmoothData AllWeights PhysicalSingularity
  SmoothRealization Blowup Counterexample damping_bound_of_regular)
open scoped Topology

variable {φ γ : ℝ → ℝ} {T : ℝ} {p q : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}

theorem weighted_rapid (hγ : Damping.RegularDamping γ) (hw : IsWeight φ)
    (hd : AllWeights φ p q) (hs : Solves γ (Ico 0 T) p q u v) :
    RapidOn T (positiveModes u) ∧ RapidOn T (positiveModes v) := by
  have hp : SmoothData p := fun s h => (Damping.Sparse.smooth_of_data hw.1 hd s h.le).1
  have hq : SmoothData q := fun s h => (Damping.Sparse.smooth_of_data hw.1 hd s h.le).2
  exact hs.rapid (fun n => hγ.2.1 n (Nat.cast_nonneg _)) hp hq hs.stiffness_control

theorem terminal_of_noTrace (hγ : Damping.RegularDamping γ) (hw : IsWeight φ)
    (hd : AllWeights φ p q) (hs : Solves γ (Ico 0 T) p q u v) (hn : NoStrongTrace (wave u) T) :
    SmoothRealization T u v ∧ Blowup T u v ∧
      ∃ c > 0, PhysicalSingularity γ φ T c (wave u) := by
  obtain ⟨ha,hb⟩ := weighted_rapid hγ hw hd hs
  obtain ⟨G,hG,hg⟩ := damping_bound_of_regular hγ
  have h₀ := fun n => hγ.2.1 _ (freq_pos n).le
  obtain ⟨c,hc,he⟩ := (noTrace_iff_escape hs ha hb hG hg h₀).mp hn
  exact ⟨hs.smooth_of_rapid ha hb hG hg,(hs.terminal_of_escape ha hb hc he).2,
    c,hc,hs.singularity ha hb hG hg h₀ hd hc he⟩

theorem counterexample_of_noTrace (hγ : Damping.RegularDamping γ) (hw : IsWeight φ)
    (hd : AllWeights φ p q) (hs : Solves γ (Ico 0 T) p q u v) (hn : NoStrongTrace (wave u) T) :
    Counterexample γ φ := by
  obtain ⟨hr,hbl,_⟩ := terminal_of_noTrace hγ hw hd hs hn
  exact ⟨p,q,T,u,v,hd,hs,hr,hbl⟩

theorem singularity_iff_noTrace (hγ : Damping.RegularDamping γ) (hw : IsWeight φ)
    (hd : AllWeights φ p q) (hs : Solves γ (Ico 0 T) p q u v) :
    (∃ c > 0, PhysicalSingularity γ φ T c (wave u)) ↔ NoStrongTrace (wave u) T :=
  ⟨fun ⟨_,_,h⟩ => h.noTrace,fun h => (terminal_of_noTrace hγ hw hd hs h).2.2⟩

theorem breakdown_iff_spectral (hw : IsWeight φ) :
    Breakdown φ ↔
      ∃ (p q : ℕ → ℝ) (T : ℝ) (u v : ℝ → ℕ → ℝ),
        AllWeights φ p q ∧ Solves (fun _ => 0) (Ico 0 T) p q u v ∧ NoStrongTrace (wave u) T := by
  constructor
  · intro h
    obtain ⟨p,q,T,u,v,hd,hs,_,_,hn⟩ := (Zero.breakdown_iff_trace hw).mp h
    exact ⟨p,q,T,u,v,hd,hs,hn⟩
  · rintro ⟨p,q,T,u,v,hd,hs,hn⟩
    obtain ⟨_,_,h⟩ := (singularity_iff_noTrace zero_regular hw hd hs).mpr hn
    exact h.undamped

end Kirchhoff.Threshold.StringEndpoint

