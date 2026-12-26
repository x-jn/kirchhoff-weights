module

import Solution

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Kirchhoff
open scoped Topology ContDiff RealInnerProductSpace

namespace Damping.Friction.Checks

example : SeparableSpace StringSpace := string_separable

example : ContDiff ℝ ∞ (fun s : ℝ => 1 + s) ∧ ∀ s : ℝ, 0 ≤ s → 1 ≤ 1 + s :=
  smooth_law

example : Dense ((powerOperator 1).domain : Set StringSpace) ∧
    IsSelfAdjoint (powerOperator 1) ∧
    (∀ x : (powerOperator 1).domain, ‖(x : StringSpace)‖^2 ≤
      ⟪(x : StringSpace),powerOperator 1 x⟫) ∧
    ((powerOperator 1).graph : Set (StringSpace × StringSpace)) =
      closure Dirichlet.classicalGraph :=
  ⟨powerOperator_dense _,powerOperator_selfAdjoint _,powerOperator_positive zero_le_one,
    laplacian_graph⟩

example (x z : StringSpace) :
    (x,z) ∈ (powerOperator 1).graph ↔
      ∃ y, (x,y) ∈ (powerOperator (1/2)).graph ∧ (y,z) ∈ (powerOperator (1/2)).graph :=
  square_root_graph x z

variable {ε T τ η : ℝ} {u₀ v₀ : ℕ → ℝ} {u v : ℝ → ℕ → ℝ}
  {x y : StringSpace} {U W : ℝ → StringSpace} {J K : Set ℝ}

example (h : Physical ε (Ico 0 T) u₀ v₀ u v) :
    ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ v t 0 = 0 :=
  h.zero

example (he : 0 < ε) (hT : 0 < T)
    (h : Damping.String.Solves (fun _ => 1/(2*√ε)) (Ico 0 T) u₀ v₀ u v) :
    Physical ε (Ico 0 (√ε*T)) u₀ (fun n => (√ε)⁻¹ * v₀ n)
      (fun t => u ((√ε)⁻¹*t)) (fun t n => (√ε)⁻¹ * v ((√ε)⁻¹*t) n) :=
  to_physical he hT h

example (he : 0 < ε) (h : Physical ε (Ici 0) u₀ (fun n => (√ε)⁻¹ * v₀ n) u v) :
    Damping.String.Solves (fun _ => 1/(2*√ε)) (Ici 0) u₀ v₀
      (fun t => u (√ε*t)) (fun t n => √ε * v (√ε*t) n) :=
  to_normalized_global he h

example (he : 0 < ε) (hu : IsStrong ε J x y U) (hw : IsStrong ε K x y W)
    (hJ : J.OrdConnected) (hK : K.OrdConnected)
    (hJ' : UniqueDiffOn ℝ J) (hK' : UniqueDiffOn ℝ K) :
    ∀ t ∈ J ∩ K, 0 ≤ t → U t = W t ∧ derivWithin U J t = derivWithin W K t :=
  hu.unique he hw hJ hK hJ' hK'

example (ε : ℝ) (he : 0 < ε) :
    ∃ x y : StringSpace,
      (∀ q : ℝ, 0 ≤ q → (∃ a, Dirichlet.Power q x a) ∧ (∃ b, Dirichlet.Power q y b)) ∧
      (∀ s : ℝ, 1 < s → ∀ r : ℝ, 0 < r → ExpDomain s r x ∧ ExpDomain s r y) ∧
      (∃ T : ℝ, 0 < T ∧ ∃ U, IsStrong ε (Ico 0 T) x y U) ∧
      ¬ ∃ W, IsStrong ε (Ici 0) x y W :=
  ghisi_gobbino ε he

example (ε : ℝ) (he : 0 < ε) :
    ¬ ∀ a b : StringSpace,
      (∀ k : ℕ, a ∈ (powerOperator k).domain ∧ b ∈ (powerOperator k).domain) →
      ∃ V, IsStrong ε (Ici 0) a b V := by
  intro h
  obtain ⟨a,b,hab,hn⟩ := open_problem_one ε he
  obtain ⟨V,hV⟩ := h a b hab
  obtain ⟨_,ha,hb,hreg,D,A,hgraph⟩ := (isStrong_iff_operator _ _ _ _ _).mp hV
  exact hn ⟨V,D,A,ha,hb,hreg,hgraph⟩

example (he : 0 < ε) (ht : 0 < τ) (hη : 0 < η) :
    ∃ (x y : StringSpace) (T : ℝ) (w : ℝ → ℝ → ℝ)
      (U : ℝ → StringSpace) (P Q : ℝ → ℝ → StringSpace),
      T ∈ Ioo 0 τ ∧ IsStrong ε (Ico 0 T) x y U ∧
      (∀ t ∈ Ico 0 T, U t =ᵐ[stringMeasure] w t ∧
        derivWithin U (Ico 0 T) t =ᵐ[stringMeasure] velocity w t) ∧
      (∀ t ∈ Ico 0 T, Dirichlet.PowerFamily (w t) (P t) ∧
        Dirichlet.PowerFamily (velocity w t) (Q t)) ∧
      (∀ b : ℝ, 0 < b →
        Tendsto (fun t => ‖P t (1/2 + b)‖^2 + ‖Q t b‖^2) (𝓝[<] T) atTop) ∧
      ¬ Dirichlet.HasGraphTrace T P Q ∧
      IsGreatest {S : ℝ | ∃ V, IsStrong ε (Ico 0 S) x y V} T ∧
      (¬ ∃ W, IsStrong ε (Icc 0 T) x y W) ∧
      (¬ ∃ W, IsStrong ε (Ici 0) x y W) ∧
      massEnergy ε w 0 = 2002000 ∧
      IntegrableOn (kinetic w) (Ico 0 T) ∧
      2 * (∫ t in Ico 0 T, kinetic w t) < η := by
  obtain ⟨a,b,T,w,V,P,Q,hT,_,_,_,hV,hr,hPQ,hb,hn,hl,hc,hg,hE,_,hi,hs,_⟩ :=
    strong_friction_short he ht hη
  exact ⟨a,b,T,w,V,P,Q,hT,hV,hr,hPQ,hb,hn,hl,hc,hg,hE,hi,hs⟩

example (he : 0 < ε) (ht : 0 < τ) (hη : 0 < η) :
    ∃ (T : ℝ) (w : ℝ → ℝ → ℝ)
      (hd : ∀ t ∈ Ico 0 T, InDomain (1/2) (w t) ∧ InDomain 0 (velocity w t))
      (z : EnergySeq × EnergySeq) (L : ℝ),
      T ∈ Ioo 0 τ ∧ NoStrongTrace w T ∧
      Tendsto (fun t => toWeakSpace ℝ _ (massPath ε w T hd t))
        (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ z)) ∧
      Tendsto (massEnergy ε w) (𝓝[<] T) (𝓝 L) ∧
      2002000 - η < L ∧ 1001000 ≤ L - Trace.energy z ∧
      L + 2 * (∫ t in Ico 0 T, kinetic w t) = 2002000 := by
  obtain ⟨_,_,T,w,hd,z,D,hT,_,hn,_,_,_,_,hs,_,hw,_,hD,hl,hbal⟩ :=
    short_friction_defect he ht hη
  refine ⟨T,w,hd,z,_,hT,hn,hw,hl,?_,?_,hbal⟩
  · linarith only [hs,hbal]
  · rwa [add_sub_cancel_left]

#print axioms string_separable
#print axioms smooth_law
#print axioms powerOperator_dense
#print axioms powerOperator_selfAdjoint
#print axioms powerOperator_positive
#print axioms laplacian_graph
#print axioms square_root_graph
#print axioms isStrong_iff_operator
#print axioms exponential_eigenvalues
#print axioms Physical.zero
#print axioms to_physical
#print axioms to_normalized_global
#print axioms IsStrong.unique
#print axioms no_global_physical
#print axioms massWave_loss
#print axioms short_friction
#print axioms ghisi_gobbino
#print axioms open_problem_one
#print axioms strong_friction_short
#print axioms short_friction_defect

end Damping.Friction.Checks
