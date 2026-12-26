module

public import Kirchhoff.Cascade.MarkBranches
public import Kirchhoff.Cascade.SharedBranch
public import Kirchhoff.Dynamics.MarkSymplectic

@[expose] public section

/-!
# Physical return branches in the actual edge sections

A switch has three oscillators and a planar edge has two. At a common
mark only the two supported modes are compared. Including and projecting
their coordinates identifies the internal derivative. For a passive
oscillator the matrix is transported using the same change of clock.
-/

noncomputable section

namespace Kirchhoff.Cascade.MarkTemplates

open Modal Modal.Mark Factors Set Function Filter
open scoped Topology

/-- Actual numbers of active oscillators, in itinerary order. -/
def modes (r : Fin 4) : ℕ := ![3, 2, 3, 2] r

/-- The supported pair as a subset of the edge's modes. -/
def inclusion (d : Bool) (r : Fin 4) : Fin 2 ↪ Fin (modes r) :=
  match r with
  | 0 => embedPair d 0
  | 1 => .refl (Fin 2)
  | 2 => embedPair d 2
  | 3 => .refl (Fin 2)

/-- Active frequency vector in the edge's clock. No absent component is
adjoined to a planar section. -/
def active (e : EdgeData) : Fin (modes e.1) → ℝ :=
  match e with
  | (0, x, y) => triple (0, x, y)
  | (1, x, y) => endpoint false (1, x, y)
  | (2, x, y) => triple (2, x, y)
  | (3, x, y) => endpoint false (3, x, y)

theorem active_template (a f g : ℝ) (r : Fin 4) (z : Profile.Quad) (d : Bool) :
    let e := Profile.template a f g r z
    ∀ i, active e (inclusion d e.1 i) = endpoint d e i := by
  intro e i
  subst e
  cases d <;> fin_cases r <;> fin_cases i <;> rfl

variable {a f g β E : ℝ} {p : ℕ} [NeZero p]

theorem active_edge (ha : 0 < a) (f g : ℝ) (b : Values p) (m : ℕ) (d : Bool) :
    let e := edgeData a f g b m
    ∀ i, active e (inclusion d e.1 i) = endpoint d e i := by
  rw [Profile.edge_eq ha]
  exact active_template a f g _ _ d

/-- The actual section dimensions are four on switches and two on
planar edges, on either of their two sides. -/
theorem section_dimension (d : Bool) (r : Fin 4) :
    Module.finrank ℝ (Coords (inclusion d r 0)) = ![4, 2, 4, 2] r := by
  rw [finrank_coords, Fintype.card_fin]
  fin_cases r <;> rfl

/-- On the final target this equality changes clocks by one factor of
the detuning. On all other half-edges its multiplier is one. -/
theorem active_key (ha : 0 < a) (f g : ℝ) (b : Values p) (r : ℕ) :
    let e := edgeData a f g b (r / 2)
    let k := atMark a f g b (halfMark r)
    ∀ i, active e (inclusion (side r) e.1 i) = a ^ offset (side r) e.1 * k.2 i := by
  intro e k i
  have he : k = key a (side r) e := (key_half a f g b r).symm
  rw [he]
  change active e (inclusion (side r) e.1 i) =
    a ^ offset (side r) e.1 * ((a ^ offset (side r) e.1)⁻¹ * endpoint (side r) e i)
  rw [mul_inv_cancel_left₀ (pow_pos ha _).ne']
  exact active_edge ha f g b (r / 2) (side r) i

/-- Lifting a periodic mark and using the local frequency on one edge
preserves every normalized passive transfer. -/
theorem active_transfer (ha : 0 < a) (β f g : ℝ) (b : Values p) (r : ℕ)
    (z : Pair) (ρ T : ℝ) :
    let e := edgeData a f g b (r / 2)
    let j := inclusion (side r) e.1
    let d := a ^ (r / 2 / 4)
    passiveTransfer β (active e) (liftState j z) (ρ / d) (d * T) =
      passiveTransfer β (markFreq a f g b (halfMark r)) z ρ T := by
  intro e j d
  have he : ∀ i, active e (j i) = (d⁻¹ • markFreq a f g b (halfMark r)) i :=
    fun i => (active_edge ha f g b (r / 2) (side r) i).trans
      (congrFun (endpoint_half a f g b r) i)
  have hd : d ≠ 0 := (pow_pos ha _).ne'
  rw [passiveTransfer_lift _ he, ← inv_mul_eq_div, passiveTransfer_dilate,
    inv_mul_cancel_left₀ hd]

/-- A physical return in one actual edge section, with its supported
derivative, external diagonal blocks, and all passive transfers. -/
def ActiveSection (a f g β E : ℝ) (b : Values p) (B : Fin 4 → Return)
    (y : Key → Pair) (T : Key → ℝ) (r : ℕ) : Prop :=
  let e := edgeData a f g b (r / 2)
  let k := atMark a f g b (halfMark r)
  let j := inclusion (side r) e.1
  let q := atSection β E k.2 (y k)
  let q' := extendParams j (active e) q
  let d := a ^ (r / 2 / 4)
  let t := physicalDuration a f g b T (halfMark r)
  ∃ c : Branch (j 0) (j 0),
    q' ∈ c.source ∧ 0 < c.time q' ∧ c.time q' = d * t ∧
    c.window ⊆ Ioo (d * t / 2) (3 * (d * t) / 2) ∧
    start q' = liftState j (y k) ∧ c.map q' = q'.2 ∧
    (restrictCoords j 0).comp ((fderiv ℝ (c.flight q'.1) q'.2).comp (includeCoords j 0)) =
      fderiv ℝ ((B k.1).flight q.1) q.2 ∧
    (∀ ρ, passiveTransfer β (active e) (start q') (ρ / d) (c.time q') =
      passiveTransfer β (markFreq a f g b (halfMark r)) (y k) ρ t) ∧
    ∀ v, fderiv ℝ (c.flight q'.1) q'.2 v =
      includeCoords j 0 (fderiv ℝ ((B k.1).flight q.1) q.2 (restrictCoords j 0 v)) +
        ∑ l : {l // l ∉ range j}, Pi.single (Branch.outer j 0 l)
          (c.block l.val q' (v (Branch.outer j 0 l)))

/-- The actual return can be taken in a fixed relative time window on
both sides. Its right-hand data are indexed only by the shared mark. -/
theorem active_section (ha : 0 < a) {B : Fin 4 → Return}
    {V : Set Key} {y : Key → Pair} {T : Key → ℝ}
    (ht : ∀ k ∈ V, 0 < T k) (hy : ∀ k ∈ V, y k ∈ sectionSet β E 0)
    (hb : ∀ k ∈ V, let q := atSection β E k.2 (y k)
      q ∈ (B k.1).source ∧ (B k.1).time q = T k ∧ (B k.1).map q = q.2 ∧
        ((B k.1).sectionDerivative q).IsInvertible)
    {b : Values p} (hV : ∀ m, atMark a f g b m ∈ V) (r : ℕ) :
    ActiveSection a f g β E b B y T r := by
  unfold ActiveSection
  intro e k j q q' d t
  have hk : k ∈ V := hV _
  obtain ⟨hsrc, htime, hfix, _⟩ := hb k hk
  let u := a ^ offset (side r) e.1
  have hu : 0 < u := pow_pos ha _
  have hfreq : ∀ i, active e (j i) = u * q.1.2 i := active_key ha f g b r
  have he : (B k.1).time q / u = d * t := by
    have htk : (B k.1).time q = T k := htime
    rw [htk]
    have h := duration_half ha f g b T r
    rw [duration, key_half] at h
    exact h
  have hpos : 0 < d * t := by
    rw [← he]
    exact div_pos ((ht k hk).trans_eq htime.symm) hu
  have hw : Ioo (d * t / 2) (3 * (d * t) / 2) ∈ 𝓝 ((B k.1).time q / u) := by
    rw [he]
    exact Ioo_mem_nhds (half_lt_self hpos) (by linarith)
  obtain ⟨c, hc, hτ, hwin⟩ := (B k.1).exists_extension j hsrc hfreq hu hw
  have hcτ : (B k.1).time q / u ∈ c.window := hτ ▸ c.time_mem _ hc
  have hstart : start q' = liftState j (y k) := by
    have hq : start q = y k := lift_read (hy k hk)
    exact (start_extendParams j (active e) ((B k.1).valid hsrc)).trans (congrArg _ hq)
  have hτ' : c.time q' = d * t := hτ.trans he
  refine ⟨c, hc, hpos.trans_eq hτ'.symm, hτ', hwin, hstart, ?_,
    (B k.1).restrict_fderiv_flight_extendParams j c hsrc hfreq hu.ne' hc hcτ, ?_, ?_⟩
  · exact ((B k.1).map_extendParams j c hsrc hfreq hu.ne' hc hcτ).trans
      (congrArg (includeCoords j 0) hfix)
  · intro ρ
    rw [hstart, hτ']
    exact active_transfer ha β f g b r _ _ _
  · intro v
    have h := (B k.1).fderiv_flight_split j c hsrc hfreq hu.ne' hc hcτ v
    have hblock := (B k.1).block_extendParams j c hsrc hfreq hu.ne' hc hcτ
    refine h.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
    intro l _
    exact congrArg (Pi.single (Branch.outer j 0 l))
      (DFunLike.congr_fun (hblock l.val).symm (v (Branch.outer j 0 l)))

end Kirchhoff.Cascade.MarkTemplates
