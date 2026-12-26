module

public import Unified.PacketLossEntry
public import Unified.PacketLossFrequency
public import Unified.PacketLossScales
public import Unified.PacketLossStep
public import Unified.StageLossDistance

@[expose] public section

/-!
# Applying the packet charge estimate at a physical trial

The retained modes cost one weighted correction, including their
whole recentered profiles. The very old bound uses the spectral box
only on the current finite support. No estimates of damping on
negative parts of a recentered ball are used for dissipation.
-/

noncomputable section
namespace Kirchhoff.Unified.Stage.PacketLoss

open Cascade (Label activeAt)
open Weights.Cluster (Param Pair assemble central tolerance)
open Forecast (Orbit oldLabels sizes)
open Forecast.Packet (Scale State newMass Frame Data)
open Damping.Waits (cutoff err one_le_freq)
open Finset Restore

variable {σ : Label → Param} {r : Label → ℝ} {s : State σ r}
    {a R α B D e w : ℝ} {S : ℕ → ℝ} {M : ℕ}

variable {p : Orbit Label} {H β F L G Z : ℝ} {V W : ℕ → ℝ} {K : ℕ}
    {ω : Label → ℝ} {γ : ℝ → ℝ} {κ : Loss.Compact}
    {b : Scale σ (scales a R)} {t : State σ (scales a R)}
    {z : ℝ → Field σ (scales a R) (support (M+1))}
    {x : support (M+1) → Pair} {h : Field σ (scales a R) (support (M+1))}
    {E : Label → ℝ}

def omitted (K M : ℕ) : Finset ℕ := (support (M+1) \ oldLabels K M).image Prod.fst

theorem omitted_ge (K M : ℕ) : ∀ l ∈ omitted K M, M/4 ≤ l+K+2 := by
  intro l hl
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  exact Forecast.omitted_recent hi

theorem Initial.samples (h₀ : Initial b t z x h α B w S)
    (hb : Frame b a R β K M ω γ) (hf : Forecast.EdgeBox a R β F L G V S W ω γ M)
    (hr : Ready a R α V S W K) (hα : α ≤ R) (hR : 2 ≤ R)
    (hd : Data b H (err V R a (M/4)) (sizes α S) E)
    (hm : Loss.Moments a R α Z S)
    (hw : Window b z D H) (hp : p.Regular H) (hc : p.active ⊆ activeAt M)
    (hal : Alignment b p z (activeAt M) D e) (hu : 0 ≤ w) (he : w ≤ e)
    (hB : 2 ≤ B) (ha : a ≤ B) :
    Samples b p t z (activeAt M) a R α H B D (err V R a (M/4)) e S (M/4) := by
  have hh (i : support (M+1)) : ‖h i‖ ≤ cutoff α S i.val.1 ^ 2 :=
    (h₀.deviation i).trans (tiny hr hα hR i.val.1).2
  have hε (l : ℕ) : cutoff α S l ≤ 1 := by simpa using hm.speed {l}
  have hs (i : support (M+1)) (hi : i.val ∉ activeAt M) :=
    passive_size h₀.zero (h₀.passive i hi) (hh i) (cutoff_pos ..).le (hε _) hB
  have h₁ : 1 ≤ B := one_le_two.trans hB
  have hA : Disjoint (activeAt M) b.old := by rw [hb.old]; exact Forecast.old_disjoint ..
  refine ⟨hw,hp,hal,hc,hA,?_,?_,?_⟩
  · intro i hi
    have hs' := spread hr hα hR hb.clock i.val
    exact ⟨center_drag hf ha hb i.property,
      Filter.Eventually.of_forall (drag_scale hf hr h₁ hb i.property),
      fun u => (hs' u).1,fun u => (hs' u).2.1,fun u => (hs' u).2.2,
      central_size h₀.zero (h₀.active i hi) ((hh i).trans
        (pow_le_one₀ (cutoff_pos ..).le (hε _))),
      central_deviation h₀.zero (h₀.central_zero i) (hh i)⟩
  · intro i hi
    exact ⟨hd.rate_le hi, hd.positive i.val hi,
      Filter.Eventually.of_forall (fun u => (hd.oldDrag _ hi u).trans
        (le_mul_of_one_le_right hd.radius h₁)),
      hs i (fun ha' => disjoint_left.mp hA ha' hi), h₀.forecast _ hi,
      retained_gap h₀.zero hi (fun _ => one_le_freq hr.scale hr.growth.le _) h₀.mass
        (h₀.shift i hi) (hε _) hu he⟩
  intro i hi _
  exact ⟨Filter.Eventually.of_forall (drag_scale hf hr h₁ hb i.property), hs i hi⟩

theorem physical_step
    (hb : Frame b a R β K M ω γ)
    (hr : Ready a R α V S W K) (hm : Loss.Moments a R α Z S)
    (hk : Bounds κ H B) (hH : H ≤ κ.U^2)
    (hs : Samples b p t z (activeAt M) a R α H B D (err V R a (M/4)) e S (M/4)) :
    |Weights.Cluster.loss (law b (support (M+1))) (scaled b (support (M+1))) z 0 D -
      Forecast.Packet.charge b p t| ≤
      κ.multiplier * err V R a (M/4) * e +
        passiveTail a R α κ.recent S (M/4) (omitted K M) := by
  refine hs.compare hk hH hr.apos hr.rpos (hr.errpos _).le ?_
    (Loss.active_card M) hm.speed ?_
  · rw [hb.old]
    exact union_subset (active_subset (Nat.lt_succ_self M)) (fun _ => Forecast.old_mem)
  intro i hi hnot
  rw [hb.old] at hnot
  exact mem_image_of_mem Prod.fst (mem_sdiff.mpr ⟨hi,hnot⟩)

end Kirchhoff.Unified.Stage.PacketLoss
