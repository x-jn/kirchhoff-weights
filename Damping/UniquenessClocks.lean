module

public import Damping.TerminalClock
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Extracting crossing times without defining spurious late nodes

Only eventual control of each fixed node and a positive lower bound for
each individual flight length are needed. Clipping is used solely for
the compactness argument.
-/

noncomputable section
namespace Damping.Clusters

open Set Filter
open scoped Topology

theorem extract_clocks {τN : ℕ → ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h₀ : ∀ᶠ n in atTop, τN n 0 = 0)
    (hb : ∀ j, ∀ᶠ n in atTop, τN n j ∈ Icc 0 B)
    (hgap : ∀ j, ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, τN n j + b ≤ τN n (j+1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : ℕ → ℝ, ∃ T : ℝ,
      T ∈ Ioc 0 B ∧ StrictMono τ ∧ τ 0 = 0 ∧ Tendsto τ atTop (𝓝 T) ∧
        ∀ j, Tendsto (fun n => τN (φ n) j) atTop (𝓝 (τ j)) := by
  let f := fun n j => (projIcc 0 B hB (τN n j)).val
  have hk : IsCompact {g : ℕ → ℝ | ∀ j, g j ∈ Icc 0 B} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨τ,hτ,φ,hφ,h⟩ := hk.tendsto_subseq (x := f)
    (fun n j => (projIcc 0 B hB (τN n j)).property)
  have hn (j : ℕ) : Tendsto (fun n => τN (φ n) j) atTop (𝓝 (τ j)) := by
    apply (tendsto_pi_nhds.mp h j).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (hb j)] with n hn
    exact congrArg Subtype.val (projIcc_of_mem hB hn)
  have hstart : τ 0 = 0 :=
    tendsto_nhds_unique (hn 0) (tendsto_const_nhds.congr'
      ((hφ.tendsto_atTop.eventually h₀).mono fun _ hn' => hn'.symm))
  have hm : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨b,hb',he⟩ := hgap j
    exact (lt_add_of_pos_right _ hb').trans_le
      (le_of_tendsto_of_tendsto ((hn j).add_const b) (hn (j+1)) (hφ.tendsto_atTop.eventually he))
  have hs : BddAbove (range τ) := ⟨B,forall_mem_range.mpr fun j => (hτ j).2⟩
  have ht := tendsto_atTop_ciSup hm.monotone hs
  exact ⟨φ,hφ,τ,_,⟨hstart ▸ hm.gt_of_tendsto ht 0,ciSup_le fun j => (hτ j).2⟩,
    hm,hstart,ht,hn⟩

end Damping.Clusters
