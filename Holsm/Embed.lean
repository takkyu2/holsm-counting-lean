module

public import Holsm.SelectedPair

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Q P B A : Op E} {r C T ε t : ℝ}
variable {α S M : ℝ}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {K Y : Op F}

lemma phi_norm (φ : Op E →⋆ₐ[ℂ] Op F) (X : Op E) : ‖φ X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le φ X

lemma phi_rot (φ : Op E →⋆ₐ[ℂ] Op F) (X : Op E) (u : ℝ) : φ (rot X u) = rot (φ X) u := by
  let _ : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Op F) := .restrictScalars ℚ ℂ _
  have hh : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  rw [rot,rot,NormedSpace.map_exp φ hh,← algebraMap_smul ℂ u,map_smul,map_smul,
    algebraMap_smul]

lemma phi_evo (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H) (X : Op E) (u : ℝ) :
    φ (evolve (Complex.I • H) X u) = evolve (Complex.I • φ H) (φ X) u := by
  rw [evo_rot h.star_eq,evo_rot (h.map φ).star_eq,map_mul,map_mul,map_star,phi_rot]

lemma Capped.map (φ : Op E →⋆ₐ[ℂ] Op F) (hc : Capped A B) : Capped (φ A) (φ B) := by
  constructor
  · simpa using (phi_norm φ _).trans hc.bound
  · simpa only [map_mul,map_sub,map_add,map_one] using congrArg φ hc.left
  · simpa only [map_mul,map_sub,map_add,map_one] using congrArg φ hc.right

lemma Micro.map {G : Type} [AddCommGroup G] [Fintype G] {d : G → Plane} {a n : G → Op E}
    {J : ℝ} (φ : Op E →⋆ₐ[ℂ] Op F) (m : Micro d a n J) :
    Micro d (φ ∘ a) (φ ∘ n) J where
  grid := m.grid
  herm i := by simp only [Function.comp_apply,← map_star,m.herm]
  charge i := by simp only [Function.comp_apply,← map_star,m.charge]
  bound i := (phi_norm φ _).trans (m.bound i)
  amount i := (phi_norm φ _).trans (m.amount i)
  disjoint i j e := (m.disjoint i j e).map φ
  off i j e := (m.off i j e).map φ
  abelian i j := (m.abelian i j).map φ
  conserve i := by simpa only [map_sum,Function.comp_apply] using! (m.conserve i).map φ
  integer := by
    have he := congrArg φ m.integer
    simpa only [phi_rot,map_sum,map_one,Function.comp_apply] using he

lemma selected_diff (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (w : Band ε) (hq : IsSelfAdjoint Q) (hy : IsSelfAdjoint Y)
    (hc : 0 < C) (hj : timeBound jet T C 0) (hs : 0 ≤ S) (hm : 0 ≤ M)
    (hb : ∀ u : ℝ, |u| ≤ (S+T)/r →
      ‖φ (evolve (Complex.I • H) Q u) - evolve (Complex.I • K) Y u‖ ≤ M) :
    ‖φ (selectedBand h r α w Q) - selectedBand k r α w Y‖ ≤
      w.C*(C*M) + w.C/(1+S)^16 * 4 := by
  let L := φ.toAlgHom.toLinearMap
  have hn (A : Op E) (B : Op F) (t : ℝ) :
      ‖φ (evolve (Complex.I • H) A t) - evolve (Complex.I • K) B t‖ ≤ ‖A‖ + ‖B‖ := by
    refine (norm_sub_le ..).trans (add_le_add ((phi_norm φ _).trans_eq ?_) ?_)
    · rw [evolve_isometry (iskew h.star_eq)]
    · rw [evolve_isometry (iskew k.star_eq)]
  have hp := clip_cap h r α hq
  have hz := clip_cap k r α hy
  refine timeBound.pair (w.fast.2 S hs) h k _ _ r L LinearMap.id (by positivity) (by positivity) ?_ ?_
  · intro t ht
    refine (((hp.evolve_cap h (t/r)).map φ).diff (hz.evolve_cap k (t/r))).trans ?_
    let D := L.comp (evoL H (t/r))
    let U := evoL K (t/r)
    change ‖D (drive h r α Q) - U (drive k r α Y)‖ ≤ _
    rw [drive,drive,map_smul,map_smul,← smul_sub,norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (drive_small hr ha)).trans ?_
    refine (hj.pair h k Q Y r D U hm (add_nonneg (norm_nonneg Q) (norm_nonneg Y))
      (fun u hu => ?_) (fun u => ?_)).trans_eq (by ring)
    · change ‖φ (evolve _ (evolve _ _ _) _) - evolve _ (evolve _ _ _) _‖ ≤ _
      rw [evo_add,evo_add,← add_div]
      apply hb
      rw [abs_div,abs_of_pos hr.1]
      exact div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add ht hu)) hr.1.le
    · change ‖φ (evolve _ (evolve _ _ _) _) - evolve _ (evolve _ _ _) _‖ ≤ _
      rw [evo_add,evo_add]
      exact hn _ _ _
  · intro u
    exact (hn _ _ _).trans ((add_le_add hp.norm hz.norm).trans_eq (by norm_num))

end Holsm
