module

public import Holsm.SpectralCut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {T : G → Op E} {k : AddChar G ℂ} {W : Submodule ℂ E}
variable {a b : ℝ}

lemma fourier_resolution (h : Translations T) : ∑ k, fourierP T k = 1 := by
  classical
  simp only [fourierP,← Finset.smul_sum]
  rw [Finset.sum_comm]
  have he (z : G) : (∑ k : AddChar G ℂ, k (-z) • T z) =
      if z = 0 then (Fintype.card G:ℝ) • (1:Op E) else 0 := by
    rw [← Finset.sum_smul,AddChar.sum_apply_eq_ite]
    split
    · rename_i hh
      have hz := neg_eq_zero.mp hh
      rw [hz,ite_eq_left rfl,h.zero,← Complex.coe_smul,Complex.ofReal_natCast]
    · rename_i hh
      simp [show z ≠ 0 by simpa using hh]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [inv_smul_smul₀ (by positivity)]

omit [FiniteDimensional ℂ E] in
lemma Fourier_preserves (hw : ∀ z, ∀ x ∈ W, T z x ∈ W) {x : E} (hx : x ∈ W)
    (k : AddChar G ℂ) : fourierP T k x ∈ W := by
  rw [fourierP,smul_apply,sum_apply,← Complex.coe_smul]
  refine W.smul_mem _ (W.sum_mem fun i _ => ?_)
  rw [smul_apply]
  exact W.smul_mem _ (hw i x hx)

lemma sector_resolution (h : Translations T) (hw : ∀ z, ∀ x ∈ W, T z x ∈ W) :
    ∑ k, finrank ℂ ↥(W ⊓ momentum T k) = finrank ℂ W := by
  let Y (k : AddChar G ℂ) := W ⊓ momentum T k
  have he (k : AddChar G ℂ) (x : W) : fourierP T k x ∈ Y k := by
    refine ⟨Fourier_preserves hw x.property k,mom_iff.mpr ?_⟩
    intro z
    rw [← eval_mul,fourier_eigen h,smul_apply]
  let P (k) : W →ₗ[ℂ] Y k :=
    LinearMap.codRestrict (Y k) ((fourierP T k).toLinearMap.comp W.subtype) (he k)
  let U (k) : Y k →ₗ[ℂ] W := Submodule.inclusion inf_le_left
  have hf (k) : (P k).comp (U k) = LinearMap.id := by
    ext x
    exact fourier_fix (mom_iff.mp x.property.2)
  have hg : ∑ k, (U k).comp (P k) = LinearMap.id := by
    ext x
    rw [LinearMap.sum_apply]
    rw [Submodule.coe_sum]
    change ∑ k, fourierP T k x.val = x.val
    rw [← sum_apply,fourier_resolution h,one_apply_eq_self]
  have ht := congrArg (LinearMap.trace ℂ W) hg
  rw [map_sum,LinearMap.trace_id] at ht
  have hh (k) : LinearMap.trace ℂ W ((U k).comp (P k)) = (finrank ℂ (Y k):ℂ) := by
    rw [LinearMap.trace_comp_comm',hf,LinearMap.trace_id]
  simp only [hh,← Nat.cast_sum] at ht
  exact Nat.cast_injective (R:=ℂ) ht

lemma count_sum (h : IsSelfAdjoint H) (t : Translations T) (hc : ∀ z, Commute (T z) H)
    (I : Set ℝ) : ∑ k, countAt H T k I = finrank ℂ (levels H I) := by
  unfold countAt inWindow
  apply sector_resolution t
  intro z x hx
  have he : Commute (T z) (proj h I) := diag_commute h (hc z) _
  rw [← proj_fixed h,← eval_mul,← he.eq,eval_mul,(proj_fixed h).mpr hx]

omit [Fintype G] in
lemma count_add (h : IsSelfAdjoint H) (hc : ∀ z, Commute (T z) H)
    (k : AddChar G ℂ) (hab : a ≤ b) :
    countAt H T k (Iic a) + countAt H T k (Ioc a b) = countAt H T k (Iic b) := by
  let U := inWindow H T k (Iic a)
  let V := inWindow H T k (Ioc a b)
  have hd : Disjoint U V := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply basis_ext h
    intro i
    rw [inner_zero_right]
    rcases le_or_gt (ev h i) a with hi|hi
    · exact levels_orth h hy.1 (apply_basis h i) (fun ho => not_lt.mpr hi ho.1)
    · exact levels_orth h hx.1 (apply_basis h i) (not_le.mpr hi)
  have hs : U ⊔ V = inWindow H T k (Iic b) := by
    apply le_antisymm
    · exact sup_le (inf_le_inf (levels_mono _ (Iic_subset_Iic.mpr hab)) le_rfl)
        (inf_le_inf (levels_mono _ Ioc_subset_Iic_self) le_rfl)
    intro x hx
    refine Submodule.mem_sup.mpr ⟨proj h (Iic a) x,⟨proj_mem h _ x,proj_momentum h hc _ hx.2⟩,
      proj h (Iic a)ᶜ x,⟨?_,proj_momentum h hc _ hx.2⟩,proj_split h _ x⟩
    apply levels_of_orth h
    intro i hi
    by_cases hu : ev h i ≤ a
    · simp [proj,diag_inner,hu]
    rw [proj,diag_inner,levels_orth h hx.1 (apply_basis h i)
      (fun ho => hi ⟨lt_of_not_ge hu,ho⟩),mul_zero]
  have ht := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hs,hd.eq_bot,finrank_bot,add_zero] at ht
  exact ht.symm

end Holsm
