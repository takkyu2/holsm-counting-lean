module

public import Holsm.Density

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {a b M T R V : ℝ} {W : Submodule ℂ E}

lemma bound_dim (h : IsSelfAdjoint H) (hw : W ≤ levels H (Iic M)) :
    finrank ℂ W ≤ (Finset.univ.filter fun i => ev h i ≤ M).card := by
  classical
  let S := Finset.univ.filter fun i => ev h i ≤ M
  let B := S.image (basisH h)
  have he : W ≤ Submodule.span ℂ (B : Set E) := by
    intro x hx
    rw [← basis_expand h x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : ev h i ≤ M
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩))
    rw [levels_orth h (hw hx) (apply_basis h i) hi,zero_smul]
    exact Submodule.zero_mem _
  refine (Submodule.finrank_mono he).trans ((finrank_span_le_card _).trans ?_)
  rw [show (B : Set E).toFinset = B by ext; simp]
  exact Finset.card_image_le

lemma thermal_bound (h : IsSelfAdjoint H) (hw : W ≤ levels H (Iic M)) (ht : 0 < T) :
    (finrank ℂ W:ℝ) * Real.exp (-M/T) ≤ thermal h T := by
  let S := Finset.univ.filter fun i => ev h i ≤ M
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound_dim h hw))
    (Real.exp_pos (-M/T)).le).trans ?_
  have he (i : Idx E) (hi : i ∈ S) : Real.exp (-M/T) ≤ Real.exp (-ev h i/T) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Finset.mem_filter.mp hi).2) ht.le)
  refine le_trans ?_ ((Finset.sum_le_sum he).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)))
  rw [Finset.sum_const,nsmul_eq_mul]

lemma thermal_log (h : IsSelfAdjoint H) (hw : W ≤ levels H (Iic M)) (ht : 0 < T)
    (hc : Real.exp R ≤ finrank ℂ W) :
    R*T-M ≤ T*Real.log (thermal h T) := by
  have hd := (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans (thermal_bound h hw ht)
  rw [← Real.exp_add] at hd
  have hl := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hd)).mpr hd
  have hm := mul_le_mul_of_nonneg_left hl ht.le
  rw [mul_add,mul_div_cancel₀ _ ht.ne'] at hm
  linarith

namespace Box

def entropy (b : Box) (u : ℝ) :=
  Real.log (finrank ℂ (levels b.H (Icc 0 (u*vol b.G))) : ℝ)/vol b.G

variable {B : Box} {q : ℤ} {J : ℝ}

lemma pressure_lower (p : B.Physical J) (ht : 0 < T) (hh : Real.exp R ≤ B.sectorCount q a b) :
    (R*T-b)/vol B.G ≤ pressureGain p T := by
  have hw : band B.H (sector B.Q q) a b ≤ levels B.H (Iic b) :=
    inf_le_left.trans (levels_mono _ Icc_subset_Iic_self)
  exact div_le_div_of_nonneg_right (thermal_log p.pos.1 hw ht hh) (vol_pos _).le

lemma entropy_lower {u : ℝ} (ha : 0 ≤ a) (hh : Real.exp R ≤ B.sectorCount q a (u*vol B.G)) :
    R/vol B.G ≤ B.entropy u := by
  have hw : band B.H (sector B.Q q) a (u*vol B.G) ≤ levels B.H (Icc 0 (u*vol B.G)) :=
    inf_le_left.trans (levels_mono _ (Icc_subset_Icc ha le_rfl))
  have hd := hh.trans (Nat.cast_le.mpr (Submodule.finrank_mono hw))
  exact div_le_div_of_nonneg_right ((Real.le_log_iff_exp_le
    ((Real.exp_pos _).trans_le hd)).mpr hd) (vol_pos _).le

end Box

end Holsm
