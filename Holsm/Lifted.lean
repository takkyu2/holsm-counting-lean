module

public import Holsm.Reset

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {H A Q P : Op E} {K W Z : Op F} {φ : Op E →⋆ₐ[ℂ] Op F} {v : E} {x : F}

lemma square_form (A : Op E) (v : E) : energy (star A * A) v = ‖A v‖^2 := by
  rw [energy,eval_mul,star_eq_adjoint,adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

lemma line_square (h : IsSelfAdjoint H) (i : Idx E) :
    star (line h i) * line h i = line h i :=
  reset_mul h ((basisH h).orthonormal.norm_eq_one i) i

lemma lifted_line (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H) (i : Idx E) (x : F) :
    energy (φ (line h i)) x = ‖φ (line h i) x‖^2 := by
  rw [← square_form,← map_star,← map_mul,line_square]

lemma lifted_diag (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H) (f : ℝ → ℂ) (x : F) :
    energy (φ (diag h f)) x =
      ∑ i, (f (ev h i)).re * ‖φ (line h i) x‖^2 := by
  simp only [diag,map_sum,map_smul,energy,sum_apply,inner_sum,Complex.re_sum,
    smul_apply,inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  have he : ⟪x,φ (line h i) x⟫_ℂ = (‖φ (line h i) x‖:ℂ)^2 := by
    have hh : star (φ (line h i)) * φ (line h i) = φ (line h i) := by
      rw [← map_star,← map_mul,line_square]
    refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (φ (line h i) x))
    rw [← adjoint_inner_right,← star_eq_adjoint,← eval_mul,hh]
  rw [he,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma lifted_mass (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H) (x : F) :
    ∑ i, ‖φ (line h i) x‖^2 = ‖x‖^2 := by
  simpa only [diag_const,one_smul,map_one,Complex.one_re,one_mul,
    show energy 1 x = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x] using
      (lifted_diag φ h (fun _ => 1) x).symm

lemma lifted_norm (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H) (f : ℝ → ℂ) (x : F) :
    ‖φ (diag h f) x‖^2 = ∑ i, ‖f (ev h i)‖^2 * ‖φ (line h i) x‖^2 := by
  rw [← square_form,← map_star,← map_mul,diag_star,diag_mul,lifted_diag]
  simp only [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

lemma lifted_high (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H) {f : ℝ → ℂ} (x : F)
    {B : ℝ} (hf : ∀ i, ev h i < B → f (ev h i) = 0) :
    B * ‖φ (diag h f) x‖^2 ≤ energy (φ H) (φ (diag h f) x) := by
  have he : energy (φ H) (φ (diag h f) x) =
      energy (φ (star (diag h f) * H * diag h f)) x := by
    rw [map_mul,map_mul,map_star,energy,energy,eval_mul,eval_mul,
      star_eq_adjoint,adjoint_inner_right]
  have he' : star (diag h f) * H * diag h f =
      star (diag h f) * diag h (fun z => (z:ℂ)) * diag h f := by rw [diag_self]
  rw [he,he',diag_star,diag_mul,diag_mul,lifted_diag,lifted_norm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ht (z : ℂ) (t : ℝ) : (conj z * (t:ℂ) * z).re = t * ‖z‖^2 := by
    rw [mul_comm (conj z),mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [ht,← mul_assoc]
  by_cases hi : ev h i < B
  · simp [hf i hi]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_not_gt hi)
    (sq_nonneg _)) (sq_nonneg _)

lemma lifted_large (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H)
    (hx : ‖x‖ = 1) {D : ℝ} (he : D ≤ energy (φ H) x) :
    ∃ i, D ≤ ev h i := by
  classical
  have h₀ : 0 < ∑ i, ‖φ (line h i) x‖^2 := by rw [lifted_mass,hx]; norm_num
  obtain ⟨j,hp⟩ : ∃ i, 0 < ‖φ (line h i) x‖^2 := by
    by_contra! hh
    exact (not_le.mpr h₀) (Finset.sum_nonpos fun i _ => hh i)
  have hc : energy (φ H) x = ∑ i, ev h i * ‖φ (line h i) x‖^2 := by
    simpa only [diag_self,Complex.ofReal_re] using lifted_diag φ h (fun z => (z:ℂ)) x
  by_contra! h'
  apply (not_lt.mpr he)
  rw [hc]
  refine lt_of_lt_of_eq (Finset.sum_lt_sum (g:=fun i => D * ‖φ (line h i) x‖^2)
    (fun i _ => mul_le_mul_of_nonneg_right (h' i).le (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right (h' j) hp⟩) ?_
  rw [← Finset.mul_sum,lifted_mass,hx,one_pow,mul_one]

end Holsm
