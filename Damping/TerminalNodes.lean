module

public import Damping.TerminalMotion
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section

/-!
# A common subsequence for the intermediate nodes

The generation times already suffice for the modal limit. This refinement
also records times of intermediate nodes and both endpoint readings of a
closed arc. All coordinates converge on a common closed interval containing
all the finite motions, including constant extensions.
-/

noncomputable section
namespace Damping.Terminal.Approximation

open Kirchhoff Set Filter
open Kirchhoff.Duration Kirchhoff.Analysis.Limit
open scoped Topology NNReal

variable {β E : ℝ} {γ : ℝ → ℝ} {P : Approximation β E γ}

def horizon (P : Approximation β E γ) : ℝ := ∑' j, P.hi j

theorem finish_le (P : Approximation β E γ) (N : ℕ) : P.finish N ≤ P.horizon := by
  have hbound := Duration.duration_bounds P.lo_pos P.duration P.stopped
  have hhi (j : ℕ) : 0 ≤ P.hi j := (P.nonneg_d N j).trans (hbound N j).2
  exact (Finset.sum_le_sum (s := Finset.range N) (fun i _ => (hbound N i).2)).trans
    (P.hi_sum.sum_le_tsum _ (fun i _ => hhi i))

namespace Trajectory

variable (S : P.Trajectory) (b : ℕ → ℕ → ℝ)

/-- Entries of b after the last actual node may be set to the final
time of that stage. They need no positive duration bound. -/
structure Nodes (S : P.Trajectory) (b : ℕ → ℕ → ℝ) where
  ψ : ℕ → ℕ
  strict : StrictMono ψ
  a : ℕ → ℝ
  times : ∀ j, Tendsto (fun N => b (S.φ (ψ N)) j) atTop (𝓝 (a j))
  x : ℝ → ℕ → ℝ
  v : ℝ → ℕ → ℝ
  contX : ∀ n, Continuous (fun t => x t n)
  contV : ∀ n, Continuous (fun t => v t n)
  convX : ∀ n, TendstoUniformlyOn (fun N t => P.Xc (S.φ (ψ N)) t n)
    (fun t => x t n) atTop (Icc 0 P.horizon)
  convV : ∀ n, TendstoUniformlyOn (fun N t => P.Vc (S.φ (ψ N)) t n)
    (fun t => v t n) atTop (Icc 0 P.horizon)

theorem nodes (hb : ∀ N j, b N j ∈ Icc 0 (P.finish N)) : Nonempty (S.Nodes b) := by
  have h₀ : ∀ _ : ℕ, (0 : ℝ) ∈ Icc 0 0 := fun _ => ⟨le_rfl,le_rfl⟩
  have hv : ∀ N j, b (S.φ N) j ∈ Icc 0 P.horizon :=
    fun N j => ⟨(hb _ j).1,(hb _ j).2.trans (P.finish_le _)⟩
  obtain ⟨φ,_,_,a,hφ,_,_,_,_,ha,_⟩ := Duration.diagonal
    (B := fun _ => 0) (G := fun _ => 0) (u := fun _ => P.horizon) (v := b ∘ S.φ)
    h₀ h₀ hv
  choose Lx hLx using P.lipschitz_X
  choose Lv hLv using P.lipschitz_V
  let A (N : ℕ) (t : ℝ) := Sum.elim (P.Xc (S.φ (φ N)) t) (P.Vc (S.φ (φ N)) t)
  have hL : ∀ i N, LipschitzWith (Sum.elim Lx Lv i) (fun t => A N t i) := by
    rintro (n | n) N
    · exact hLx n _
    · exact hLv n _
  have hA : ∀ N t i, |A N t i| ≤ 1 := by
    rintro N t (n | n)
    · exact (P.bounded _ t n).1
    · exact (P.bounded _ t n).2
  obtain ⟨ψ,hψ,w,hw,_,hl⟩ :=
    diagonal_compact_lipschitz (a := A) (B := fun _ => 1) hL hA
  exact ⟨⟨φ ∘ ψ,hφ.comp hψ,a,fun j => (ha j).comp hψ.tendsto_atTop,
    (fun t n => w t (.inl n)),(fun t n => w t (.inr n)),
    fun n => (hw (.inl n)).continuous,fun n => (hw (.inr n)).continuous,
    fun n => hl _ isCompact_Icc (.inl n),fun n => hl _ isCompact_Icc (.inr n)⟩⟩

namespace Nodes

variable {S : P.Trajectory} {b : ℕ → ℕ → ℝ} (W : S.Nodes b)

abbrev stage (N : ℕ) : ℕ := S.φ (W.ψ N)

theorem grows : Tendsto W.stage atTop atTop :=
  S.strict.tendsto_atTop.comp W.strict.tendsto_atTop

theorem ends : Tendsto (fun N => P.finish (W.stage N)) atTop (𝓝 S.T) :=
  S.ends.comp W.strict.tendsto_atTop

theorem agree {t : ℝ} (ht : t ∈ Icc 0 S.T) (n : ℕ) :
    W.x t n = S.x t n ∧ W.v t n = S.v t n := by
  have hcl : IsClosed {s : ℝ | W.x s n = S.x s n ∧ W.v s n = S.v s n} :=
    (isClosed_eq (W.contX n) (S.contX n)).inter (isClosed_eq (W.contV n) (S.contV n))
  rw [← closure_Ioo S.pos.ne] at ht
  refine closure_minimal ?_ hcl ht
  intro s hs
  have hs' : s ∈ Icc 0 P.horizon := ⟨hs.1.le,hs.2.le.trans S.bounded⟩
  exact ⟨tendsto_nhds_unique ((W.convX n).tendsto_at hs')
      ((S.convX.coord (Ioo_subset_Ico_self hs) n).comp W.strict.tendsto_atTop),
    tendsto_nhds_unique ((W.convV n).tendsto_at hs')
      ((S.convV.coord (Ioo_subset_Ico_self hs) n).comp W.strict.tendsto_atTop)⟩

/-- Pointwise convergence at moving times, without a choice of side at
any intermediate join. -/
theorem moving {u : ℕ → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t))
    (hm : ∀ᶠ N in atTop, u N ∈ Icc 0 (P.finish (W.stage N))) (n : ℕ) :
    Tendsto (fun N => P.X (W.stage N) (u N) n) atTop (𝓝 (S.x t n)) ∧
    Tendsto (fun N => P.V (W.stage N) (u N) n) atTop (𝓝 (S.v t n)) := by
  have ht : t ∈ Icc 0 S.T :=
    ⟨ge_of_tendsto hu (hm.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hu W.ends (hm.mono fun _ h => h.2)⟩
  have hu' : Tendsto u atTop (𝓝[Icc 0 P.horizon] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,hm.mono fun _ h => ⟨h.1,h.2.trans (P.finish_le _)⟩⟩
  rw [← (W.agree ht n).1,← (W.agree ht n).2]
  exact ⟨((W.convX n).tendsto_comp (W.contX n).continuousWithinAt hu').congr'
      (hm.mono fun _ h => congrFun (P.Xc_eq h) n),
    ((W.convV n).tendsto_comp (W.contV n).continuousWithinAt hu').congr'
      (hm.mono fun _ h => congrFun (P.Vc_eq h) n)⟩

theorem readings (hb : ∀ N j, b N j ∈ Icc 0 (P.finish N)) (j n : ℕ) :
    Tendsto (fun N => P.X (W.stage N) (b (W.stage N) j) n) atTop (𝓝 (S.x (W.a j) n)) ∧
    Tendsto (fun N => P.V (W.stage N) (b (W.stage N) j) n) atTop (𝓝 (S.v (W.a j) n)) :=
  W.moving (W.times j) (Eventually.of_forall fun _ => hb _ j) n

theorem separation {lo : ℕ → ℝ}
    (hb : ∀ j, ∀ᶠ N in atTop, lo j ≤ b N (j+1) - b N j) (j : ℕ) :
    lo j ≤ W.a (j+1) - W.a j :=
  ge_of_tendsto ((W.times _).sub (W.times _)) (W.grows.eventually (hb j))

theorem strict_times {lo : ℕ → ℝ} (hlo : ∀ j, 0 < lo j)
    (hb : ∀ j, ∀ᶠ N in atTop, lo j ≤ b N (j+1) - b N j) :
    StrictMono W.a :=
  strictMono_nat_of_lt_succ fun j => sub_pos.mp ((hlo j).trans_le (W.separation hb j))

/-- Every complete generation is covered by a fixed initial segment of
the node list. Consequently the two time limits agree. -/
theorem terminal (hb : ∀ N j, b N j ∈ Icc 0 (P.finish N)) (hma : Monotone W.a)
    (hcofinal : ∀ i, ∃ j, ∀ᶠ N in atTop, start (P.d N) i ≤ b N j) :
    Tendsto W.a atTop (𝓝 S.T) := by
  have hle (j : ℕ) : W.a j ≤ S.T := le_of_tendsto_of_tendsto (W.times j) W.ends
    (Eventually.of_forall fun N => (hb (W.stage N) j).2)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨i,hi⟩ := ((tendsto_start_tsum S.summable).eventually (eventually_gt_nhds hr)).exists
    obtain ⟨j,hj⟩ := hcofinal i
    have h : start S.d i ≤ W.a j :=
      le_of_tendsto_of_tendsto
        ((tendsto_start (D := P.d ∘ S.φ) S.durations i).comp W.strict.tendsto_atTop)
        (W.times j) (W.grows.eventually hj)
    filter_upwards [eventually_ge_atTop j] with k hk using hi.trans_le (h.trans (hma hk))
  · intro r hr
    exact Eventually.of_forall fun j => (hle j).trans_lt hr

theorem passive_at_node (hb : ∀ N j, b N j ∈ Icc 0 (P.finish N)) {j n : ℕ} {ε : ℝ}
    (h : ∀ᶠ N in atTop, P.X N (b N j) n ^ 2 + P.V N (b N j) n ^ 2 ≤ ε^2) :
    S.x (W.a j) n ^ 2 + S.v (W.a j) n ^ 2 ≤ ε^2 := by
  obtain ⟨hx,hv⟩ := W.readings hb j n
  exact le_of_tendsto ((hx.pow 2).add (hv.pow 2)) (W.grows.eventually h)

/-- A fixed generation boundary is a fixed node. The time obtained by
passing to the nodes is exactly the previously chosen generation time. -/
theorem boundary {k : ℕ → ℕ} (hk : ∀ i, ∀ᶠ N in atTop, b N (k i) = start (P.d N) i)
    (i : ℕ) : W.a (k i) = start S.d i :=
  tendsto_nhds_unique_of_eventuallyEq (W.times (k i))
    ((tendsto_start (D := P.d ∘ S.φ) S.durations i).comp W.strict.tendsto_atTop)
    (W.grows.eventually (hk i))

/-- Project a physical time to the moving finite interval. This covers
both endpoints even if consecutive joins alternate sides of the limit. -/
theorem closed_arc (hb : ∀ N j, b N j ∈ Icc 0 (P.finish N)) {l r : ℕ}
    (hlr : ∀ᶠ N in atTop, b N l ≤ b N r)
    {t : ℝ} (ht : t ∈ Icc (W.a l) (W.a r)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 t) ∧
      (∀ᶠ N in atTop, u N ∈ Icc (b (W.stage N) l) (b (W.stage N) r)) ∧
      ∀ n, Tendsto (fun N => P.X (W.stage N) (u N) n) atTop (𝓝 (S.x t n)) ∧
        Tendsto (fun N => P.V (W.stage N) (u N) n) atTop (𝓝 (S.v t n)) := by
  let u (N : ℕ) := max (b (W.stage N) l) (min t (b (W.stage N) r))
  have hu : Tendsto u atTop (𝓝 t) := by
    simpa only [min_eq_left ht.2,max_eq_right ht.1] using
      (W.times l).max ((tendsto_const_nhds (x := t)).min (W.times r))
  have hmem : ∀ᶠ N in atTop, u N ∈ Icc (b (W.stage N) l) (b (W.stage N) r) := by
    filter_upwards [W.grows.eventually hlr] with N hN
    exact ⟨le_max_left _ _,max_le hN (min_le_right _ _)⟩
  exact ⟨u,hu,hmem,W.moving hu (hmem.mono fun _ h =>
    ⟨(hb _ l).1.trans h.1,h.2.trans (hb _ r).2⟩)⟩

theorem arc_mass (hb : ∀ N j, b N j ∈ Icc 0 (P.finish N)) (ha : StrictMono W.a)
    {l r : ℕ} (hlr : ∀ᶠ N in atTop, b N l ≤ b N r) {F : Finset ℕ}
    (hp : ∀ᶠ N in atTop, ∀ s ∈ Icc (b N l) (b N r), ∀ n ∉ F,
      |P.X N s n| ≤ P.A n ∧ |P.V N s n| ≤ P.A n)
    {t : ℝ} (ht : t ∈ Icc (W.a l) (W.a r)) :
    E / 2 ≤ ∑ n ∈ F, (S.x t n ^ 2 + S.v t n ^ 2) := by
  obtain ⟨u,_,hm,hl⟩ := W.closed_arc hb hlr ht
  have hpass (n : ℕ) (hn : n ∉ F) : |S.x t n| ≤ P.A n ∧ |S.v t n| ≤ P.A n := by
    have hf : ∀ᶠ N in atTop,
        |P.X (W.stage N) (u N) n| ≤ P.A n ∧ |P.V (W.stage N) (u N) n| ≤ P.A n := by
      filter_upwards [hm,W.grows.eventually hp] with N hN h using h _ hN n hn
    exact ⟨le_of_tendsto (hl n).1.abs (hf.mono fun _ h => h.1),
      le_of_tendsto (hl n).2.abs (hf.mono fun _ h => h.2)⟩
  have h₀ : 0 ≤ W.a l := ge_of_tendsto (W.times l)
    (Eventually.of_forall fun N => (hb (W.stage N) l).1)
  have h₁ : W.a (r+1) ≤ S.T := le_of_tendsto_of_tendsto (W.times _) W.ends
    (Eventually.of_forall fun N => (hb (W.stage N) _).2)
  have ht' : t ∈ Ico 0 S.T :=
    ⟨h₀.trans ht.1,ht.2.trans_lt ((ha (Nat.lt_succ_self _)).trans_le h₁)⟩
  have he := S.energy ht'
  have hem : modalEnergy β S.x S.v t ∈ Ioc 0 1 :=
    ⟨by linarith [he.1,P.energy_pos],he.2.trans P.energy_le⟩
  refine le_trans (b := modalEnergy β S.x S.v t - E / 4) (by linarith [he.1]) ?_
  apply Escape.active_of_passive (B := 0) (G := 0) P.hβ hem ⟨le_rfl,by linarith [P.hβ.1]⟩
    le_rfl (S.modes.rapidX.square.summable ht') (S.modes.rapidV.square.summable ht') _
    P.square P.small hpass
  simp [modalEnergy,modalStrain]

end Nodes
end Trajectory
end Damping.Terminal.Approximation
