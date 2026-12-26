module

public import Kirchhoff.Gevrey.MeanTransferRaw

@[expose] public section

/-!
# The low-frequency future from actual observed means

Every generation may have an independent list of means. The total variation
within each generation has a common bound. This bound is chosen after the
far cutoff, and no step of the proof requires the means to be stationary.
-/

noncomputable section

namespace Kirchhoff.Gevrey.MeanTransfer.Future

open Real Set Finset Filter Averaging Cascade Trial
open Gluing (Pair)
open Kirchhoff.Gevrey.MeanTransfer.Path (cut count beginAt lastIndex)
open scoped Topology

variable {M V a : ℝ} {X : Shift} {P Q δ J : ℝ} {K W : ℕ}

/-- The conclusion is a two-sided bound for the squared Euclidean norm. -/
def Budget (M V a : ℝ) (X : Shift) (P Q δ J : ℝ) (K W : ℕ) : Prop :=
  ∀ {N : ℕ} {w : ℕ → ℕ} {μ β E L D b : ℝ} {S : ℕ} {Ω : Label → ℝ}
    {U : ℕ → Far.Arc (Mode N)} {i : Mode N} {y : ℕ → Pair} {first stop : ℕ},
    0 < μ → Far.Arc.control μ β E L ≤ M → D ≤ M →
    (∀ m ≤ 4*N, w m ≤ Path.wait a J X (m/4) + W) →
    Frequencies.Admissible S Ω → Far.Scaled S Ω a w U →
    P * a^i.val.1 ≤ Ω i.val → Ω i.val ≤ Q * a^i.val.1 →
    (∀ k < cut w N, Far.Arc.Valid μ β E L D b (U k)) →
    Raw.Cap N w (Raw.increment U b) V →
    (∀ k < cut w N, y (k+1) = (U k).action b i (y k)) →
    cut w (min N (i.val.1+K+1)) ≤ first → first ≤ stop → stop ≤ cut w N →
    Distortion (δ * Path.H a J X i.val.1) (pairSq (y first)) (pairSq (y stop))

theorem eventual_budget (ha : 1 < a) (hx : 0 < X.x) (M : ℝ) (hP : 0 < P) (Q : ℝ)
    (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ W : ℕ, ∀ V ≥ (0:ℝ), ∀ᶠ J : ℕ in atTop,
      Budget M V a X P Q δ J K W := by
  obtain ⟨K₀,hk⟩ := FarSum.profile_product ha hx M (Frequencies.scaleBound_pos hP Q).le
    (Path.factor_ge_one ha) hδ
  filter_upwards [eventually_ge_atTop K₀] with K hK
  intro W V hV
  obtain ⟨J₀,_,E₀,he,hb⟩ := hk K hK V hV 0 le_rfl
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop J₀),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (FarSum.profileFactor a X)),
    Raw.eventual_factor a X W] with J hJ hj hW
  intro N w μ β E L D b S Ω U i y first stop
    hμ hm hd hw had hs hl hu hv ht hy hf hle hstop
  rcases hle.eq_or_lt with heq | hne
  · subst stop
    have hpos := (FarSum.profile_clock ha hx hj).positive (FarSum.profile_weight ha hx) i.val.1
    exact (Distortion.refl _).mono (sizeSq_nonneg _ _) (sizeSq_nonneg _ _)
      (mul_nonneg hδ.le hpos.le)
  obtain ⟨j₀, n, hrun⟩ := Path.split_run hne hstop
  let t := beginAt w first j₀
  let q := lastIndex w first stop j₀
  let A := fun r => along U b i y (t r)
  let B := fun r k => (A r k).mean
  have hpiece : ∀ r ≤ n, Path.Piece N w (j₀+r) (t r) (q r) :=
    fun _ hr => hrun.piece hr
  have hfar := hrun.far hf
  have hrate : ∀ r ≤ n, ∀ k ≤ q r, (A r k).ρ ≤
      FarSum.freq a (Frequencies.scaleBound P Q) i.val.1 (j₀+r) :=
    fun r hr _ hk' => (hpiece r hr).freq_le (zero_lt_one.trans ha) had hs i hl hu
      (by omega) hk'
  have hcount : ∀ r ≤ n, ↑(q r + 1) ≤ Path.factor a * Path.H a J X (j₀+r) := by
    intro r hr
    have h := hpiece r hr
    exact le_trans (Nat.cast_le.mpr h.count_le) (Path.count_bound ha hx hj hW hw h.generation)
  have hchain : ∀ r ≤ n, Chain M (A r) (q r) :=
    fun r hr => along_chain hμ hm hd (fun _ hk' => hv _ ((hpiece r hr).valid hk'))
      (fun _ hk' => hy _ ((hpiece r hr).valid hk'))
  have hjoin : ∀ r < n, (A r (q r)).S (A r (q r)).T = (A (r+1) 0).S 0 := by
    intro r hr
    unfold A
    rw [along_finish (hy _ ((hpiece r hr.le).valid le_rfl)), along_start]
    unfold t q
    rw [hrun.link hr]
  have hmean : ∀ r ≤ n, ∀ k ≤ q r, Admissible M (B r k) :=
    fun r hr k hk' => ((hchain r hr).valid k hk').mean_bounds
  have hvar : ∀ r ≤ n, variation (B r) (q r) ≤ V :=
    fun r hr => ht.means (hpiece r hr)
  have hmis : ∀ r ≤ n, mismatch (A r) (B r) (q r) ≤
      0 + Path.factor a * Path.H a J X (j₀+r) * 0 := by
    intro r _
    simp [mismatch,B]
  have he' : (∑ _r ∈ range (n+1), (0 : ℝ)) ≤ E₀ := by simpa using he.le
  have result := hb J hJ (η := fun _ => 0) (Nat.le_of_lt hfar) hchain hjoin hmean
    hrate hcount hvar hmis (fun _ _ => le_rfl) he'
  unfold A at result
  rw [along_start, along_finish (hy _ ((hpiece n le_rfl).valid le_rfl))] at result
  unfold t q at result
  rw [hrun.block_eq le_rfl, hrun.start_eq, hrun.finish_eq] at result
  exact result

end Kirchhoff.Gevrey.MeanTransfer.Future

#print axioms Kirchhoff.Gevrey.MeanTransfer.Future.eventual_budget
