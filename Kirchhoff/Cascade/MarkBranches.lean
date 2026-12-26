module

public import Kirchhoff.Cascade.MarkTemplates
public import Kirchhoff.Dynamics.MarkPersistence

@[expose] public section

/-!
# Continuation of all four marked returns

The physical energy and the constant coefficient are fixed. A nondegenerate
return through each nominal marked crossing gives a smooth family in its two
active frequencies. The phase tag distinguishes the two different periodic
orbits on a common frequency pair. The final target uses the same family as
the first source of the next generation.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Modal Modal.Mark Factors Set Filter
open scoped ContDiff Topology

abbrev Frequencies₂ := Fin 2 → ℝ
abbrev Point := Params (0 : Fin 2)
abbrev Return := Branch (0 : Fin 2) 0

variable {a f g β E : ℝ}

/-- Restore the physical settings at a marked state. -/
def atSection (β E : ℝ) (h : Frequencies₂) (z : Pair) : Point :=
  (((β,E),h), read 0 z)

/-- The local continuation retains its own time window and the
nondegeneracy of the return on the independent section coordinates. -/
theorem continue_mark (p : Point) (b : Return) {ν : Frequencies₂}
    (he : p.1 = ((β, E), ν)) (hp : p ∈ b.source) (ht : 0 < b.time p)
    (hfix : b.map p = p.2)
    (hker : ∀ u, fderiv ℝ (b.flight p.1) p.2 u = u → u = 0) :
    ∃ W : Set Frequencies₂, IsOpen W ∧ ν ∈ W ∧
      ∃ (y : Frequencies₂ → Pair) (T : Frequencies₂ → ℝ),
        y ν = start p ∧ T ν = b.time p ∧
        ContDiffOn ℝ ∞ y W ∧ ContDiffOn ℝ ∞ T W ∧
        ∀ h ∈ W, 0 < T h ∧ y h ∈ sectionSet β E 0 ∧
          flow β h (y h) (T h) = y h ∧
          let q := atSection β E h (y h)
          q ∈ b.source ∧ b.time q = T h ∧ b.map q = q.2 ∧
            (b.sectionDerivative q).IsInvertible := by
  obtain ⟨d, hd, _, hdpoint⟩ := Branch.exists_family hp hfix hker
  let A (h : Frequencies₂) : Settings (Fin 2) := ((β,E),h)
  let q (h : Frequencies₂) : Point := (A h, d.point (A h))
  have hA : ContDiff ℝ ∞ A := contDiff_const.prodMk contDiff_id
  have hν : A ν = p.1 := he.symm
  have hq : q ν = p := by simp only [q, hν, hdpoint]
  have hq' (h) (hh : A h ∈ d.base) : ContDiffAt ℝ ∞ q h :=
    hA.contDiffAt.prodMk ((d.contDiffAt_point hh).comp h hA.contDiffAt)
  have hb (h) (hh : A h ∈ d.base) : q h ∈ b.source := d.source hh
  have hT (h) (hh : A h ∈ d.base) : ContDiffAt ℝ ∞ (b.time ∘ q) h :=
    (b.contDiffAt_time (hb h hh)).comp h (hq' h hh)
  let W := {h | A h ∈ d.base ∧ 0 < b.time (q h)}
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun h hh => ?_
    exact inter_mem ((d.open_base.preimage hA.continuous).mem_nhds hh.1)
      ((hT h hh.1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hh.2))
  refine ⟨W, ho, ⟨hν.symm ▸ hd, by rwa [hq]⟩, start ∘ q, b.time ∘ q,
    congrArg start hq, congrArg b.time hq, ?_, ?_, ?_⟩
  · exact fun h hh =>
      ((contDiffAt_start (b.valid (hb h hh.1))).comp h (hq' h hh.1)).contDiffWithinAt
  · exact fun h hh => (hT h hh.1).contDiffWithinAt
  · intro h hh
    have hvalid : (q h).2 ∈ domain β E 0 := b.valid (hb h hh.1)
    have hpoint : atSection β E h ((start ∘ q) h) = q h := by
      simp only [atSection, Function.comp_apply, start, read_lift]
      rfl
    refine ⟨hh.2, lift_mem_section hvalid, d.periodic hh.1, ?_⟩
    rw [hpoint]
    exact ⟨hb h hh.1, rfl, d.fixed hh.1, d.invertible _ hh.1 _ (d.point_mem _ hh.1)⟩

theorem key_nominal_fst (a f g : ℝ) (r : Fin 4) :
    (key a false (Profile.nominal a f g r)).1 = r := by
  fin_cases r <;> rfl

private theorem phase_near (k : Key) :
    ∀ᶠ x : Key in 𝓝 k, x.1 = k.1 :=
  ((isOpen_discrete ({k.1} : Set (Fin 4))).preimage continuous_fst).mem_nhds
    (show k.1 ∈ ({k.1} : Set (Fin 4)) from rfl)

private theorem open_phases {W : Fin 4 → Set Frequencies₂} (ho : ∀ r, IsOpen (W r)) :
    IsOpen {k : Key | k.2 ∈ W k.1} := by
  refine isOpen_iff_mem_nhds.mpr fun k hk => ?_
  filter_upwards [phase_near k, ((ho k.1).preimage continuous_snd).mem_nhds hk] with x hx h
  exact show x.2 ∈ W x.1 by rw [hx]; exact h

private theorem continuous_phases {X : Type*} [TopologicalSpace X]
    {F : Fin 4 → Frequencies₂ → X} {W : Fin 4 → Set Frequencies₂}
    (ho : ∀ r, IsOpen (W r)) (hc : ∀ r, ContinuousOn (F r) (W r)) :
    ContinuousOn (fun k : Key => F k.1 k.2) {k : Key | k.2 ∈ W k.1} := by
  intro k hk
  have h : ContinuousAt (fun x : Key => F k.1 x.2) k :=
    ((hc k.1).continuousAt ((ho k.1).mem_nhds hk)).comp continuousAt_snd
  apply ContinuousAt.continuousWithinAt
  apply h.congr
  filter_upwards [phase_near k] with x hx
  exact congrArg (fun r => F r x.2) hx.symm

/-- Assemble the four smooth continuations on the disjoint union of
their frequency domains. No information about passive labels enters
the choice of the open set or either of the continued functions. -/
theorem continue_four (p : Fin 4 → Point) (b : Fin 4 → Return)
    (H : ∀ r, (p r).1 = ((β, E), (key a false (Profile.nominal a f g r)).2) ∧
      p r ∈ (b r).source ∧ 0 < (b r).time (p r) ∧ (b r).map (p r) = (p r).2 ∧
      ∀ u, fderiv ℝ ((b r).flight (p r).1) (p r).2 u = u → u = 0) :
    ∃ (V : Set Key) (y : Key → Pair) (T : Key → ℝ),
      IsOpen V ∧ (∀ r, V ∈ 𝓝 (key a false (Profile.nominal a f g r))) ∧
      ContinuousOn y V ∧ ContinuousOn T V ∧
      (∀ k ∈ V, 0 < T k) ∧ (∀ k ∈ V, y k ∈ sectionSet β E 0) ∧
      (∀ k ∈ V, flow β k.2 (y k) (T k) = y k) ∧
      (∀ r, let k := key a false (Profile.nominal a f g r)
        y k = start (p r) ∧ T k = (b r).time (p r)) ∧
      (∀ r, ContDiffOn ℝ ∞ (fun h => y (r,h)) {h | (r,h) ∈ V} ∧
        ContDiffOn ℝ ∞ (fun h => T (r,h)) {h | (r,h) ∈ V}) ∧
      ∀ k ∈ V, let q := atSection β E k.2 (y k)
        q ∈ (b k.1).source ∧ (b k.1).time q = T k ∧ (b k.1).map q = q.2 ∧
          ((b k.1).sectionDerivative q).IsInvertible := by
  have step := fun r => continue_mark (p r) (b r) (H r).1 (H r).2.1
    (H r).2.2.1 (H r).2.2.2.1 (H r).2.2.2.2
  choose W ho hν hrest using step
  choose y T hy hT hcy hcT hm using hrest
  refine ⟨{k : Key | k.2 ∈ W k.1}, fun k => y k.1 k.2, fun k => T k.1 k.2,
    open_phases ho, ?_, continuous_phases ho (fun r => (hcy r).continuousOn),
    continuous_phases ho (fun r => (hcT r).continuousOn),
    fun k hk => (hm k.1 k.2 hk).1, fun k hk => (hm k.1 k.2 hk).2.1,
    fun k hk => (hm k.1 k.2 hk).2.2.1, ?_, fun r => ⟨hcy r, hcT r⟩,
    fun k hk => (hm k.1 k.2 hk).2.2.2⟩
  · intro r
    apply (open_phases ho).mem_nhds
    simp only [mem_ofPred_eq, key_nominal_fst]
    exact hν r
  · intro r
    simp only [key_nominal_fst]
    exact ⟨hy r, hT r⟩

/-- Four individual marked returns at the nominal frequencies suffice to
obtain the neighborhood and return data used in the spectator exclusions. -/
theorem exists_marked_families
    (H : ∀ r : Fin 4, ∃ p : Point, ∃ b : Return,
      p.1 = ((β, E), (key a false (Profile.nominal a f g r)).2) ∧
      p ∈ b.source ∧ 0 < b.time p ∧ b.map p = p.2 ∧
      ∀ u, fderiv ℝ (b.flight p.1) p.2 u = u → u = 0) :
    ∃ (V : Set Key) (y : Key → Pair) (T : Key → ℝ),
      IsOpen V ∧ (∀ r, V ∈ 𝓝 (key a false (Profile.nominal a f g r))) ∧
      ContinuousOn y V ∧ ContinuousOn T V ∧
      (∀ k ∈ V, 0 < T k) ∧ (∀ k ∈ V, y k ∈ sectionSet β E 0) ∧
      (∀ k ∈ V, flow β k.2 (y k) (T k) = y k) ∧
      ∀ r, ContDiffOn ℝ ∞ (fun h => y (r,h)) {h | (r,h) ∈ V} ∧
        ContDiffOn ℝ ∞ (fun h => T (r,h)) {h | (r,h) ∈ V} := by
  choose p b hb using H
  obtain ⟨V, y, T, ho, hV, hy, hT, ht, hsec, hret, _, hsm, _⟩ := continue_four p b hb
  exact ⟨V, y, T, ho, hV, hy, hT, ht, hsec, hret, hsm⟩

/-- The same box controls the incident marked families and the connection
data. The positive bounds on the normalized periods are independent of the
factor period, the width, the starting generation and the truncation. -/
theorem compact_marked_families (ha : 0 < a) {U : Set EdgeData}
    (hU : ∀ r : Fin 4, Profile.template a f g r ⁻¹' U ∈ 𝓝 (fun _ => 1))
    (H : ∀ r : Fin 4, ∃ p : Point, ∃ b : Return,
      p.1 = ((β, E), (key a false (Profile.nominal a f g r)).2) ∧
      p ∈ b.source ∧ 0 < b.time p ∧ b.map p = p.2 ∧
      ∀ u, fderiv ℝ (b.flight p.1) p.2 u = u → u = 0) :
    ∃ (V : Set Key) (y : Key → Pair) (T : Key → ℝ),
      IsOpen V ∧ (∀ r, V ∈ 𝓝 (key a false (Profile.nominal a f g r))) ∧
      ContinuousOn y V ∧ ContinuousOn T V ∧
      (∀ k ∈ V, 0 < T k) ∧ (∀ k ∈ V, y k ∈ sectionSet β E 0) ∧
      (∀ k ∈ V, flow β k.2 (y k) (T k) = y k) ∧
      ∃ lo hi : ℝ, 0 < lo ∧ lo < 1 ∧ 1 < hi ∧
        ∃ S : Set EdgeData, IsCompact S ∧ S ⊆ U ∧ (∀ d, MapsTo (key a d) S V) ∧
          (∀ (p : ℕ) [NeZero p], ∀ b : Values p, b ∈ box lo hi → ∀ m, edgeData a f g b m ∈ S) ∧
          ∃ L M : ℝ, 0 < L ∧ 1 ≤ M ∧
            ∀ d e, e ∈ S → L ≤ duration a T d e ∧ duration a T d e ≤ M := by
  obtain ⟨V, y, T, ho, hV, hy, hT, ht, hsec, hret, _⟩ := exists_marked_families H
  obtain ⟨lo, hi, hlo, hl, hh, S, hc, hs, hm, hb⟩ := compact_box ha f g hU hV
  refine ⟨V, y, T, ho, hV, hy, hT, ht, hsec, hret, lo, hi, hlo, hl, hh, S, hc, hs, hm,
    hb, ?_⟩
  exact uniform_duration hc (fun d => continuousOn_duration a hT (hm d))
    (fun d _ he => duration_pos ha ht (hm d he))

end Kirchhoff.Cascade.MarkTemplates
