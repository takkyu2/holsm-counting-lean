module

public import Holsm.Box
public import Holsm.Guard

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {H A Q P : Op E} {K W Z : Op F} {φ : Op E →⋆ₐ[ℂ] Op F} {v : E} {x : F}

/-- Matrix units resetting the physical region to a ground vector. -/
def resetOp (h : IsSelfAdjoint H) (v : E) (i : Idx E) : Op E :=
  InnerProductSpace.rankOne ℂ v (basisH h i)

lemma reset_mul (h : IsSelfAdjoint H) (hv : ‖v‖ = 1) (i : Idx E) :
    star (resetOp h v i) * resetOp h v i = line h i := by
  ext y
  apply basis_ext h
  intro j
  rw [eval_mul,star_eq_adjoint,adjoint_inner_right,line_apply,
    resetOp,InnerProductSpace.rankOne_apply,InnerProductSpace.rankOne_apply,
    inner_smul_left,inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    hv,inner_conj_symm]
  simp [mul_comm]

lemma reset_sum (h : IsSelfAdjoint H) (hv : ‖v‖ = 1) :
    ∑ i, star (φ (resetOp h v i)) * φ (resetOp h v i) = 1 := by
  simp only [← map_star,← map_mul,reset_mul h hv,← map_sum,line_sum,map_one]

lemma reset_zero (h : IsSelfAdjoint H) (hv : H v = 0) (i : Idx E) :
    φ H * φ (resetOp h v i) = 0 := by
  have hh : H * resetOp h v i = 0 := by
    ext y
    rw [eval_mul,resetOp,InnerProductSpace.rankOne_apply,map_smul,hv,smul_zero]
    rfl
  rw [← map_mul,hh,map_zero]

lemma reset_energy (h : IsSelfAdjoint H) (hv : ‖v‖ = 1)
    (hz : ∀ A, Commute Z (φ A)) (x : F) :
    ∑ i, energy Z (φ (resetOp h v i) x) = energy Z x := by
  have he (i : Idx E) :
      energy Z (φ (resetOp h v i) x) =
      (⟪x,(star (φ (resetOp h v i)) * φ (resetOp h v i)) (Z x)⟫_ℂ).re := by
    rw [energy,← eval_mul,(hz _).eq,eval_mul,eval_mul,star_eq_adjoint,adjoint_inner_right]
  simp only [he,← Complex.re_sum,← inner_sum,← sum_apply,reset_sum h hv,one_apply_eq_self]
  rfl

lemma reset_mass (h : IsSelfAdjoint H) (hv : ‖v‖ = 1) (x : F) :
    ∑ i, ‖φ (resetOp h v i) x‖^2 = ‖x‖^2 := by
  have he (y : F) : energy 1 y = ‖y‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) y
  simpa only [he] using reset_energy h hv (fun A => Commute.one_left (φ A)) x

lemma split_energy (φ : Op E →⋆ₐ[ℂ] Op F) (H : Op E) (Z W : Op F) (x : F) :
    energy (φ H + Z + W) x = energy (φ H) x + energy Z x + energy W x := by
  simp only [energy,add_apply,inner_add_right,Complex.add_re]

lemma lifted_energy (h : IsSelfAdjoint H) (hv : ‖v‖ = 1) (hg : H v = 0)
    (hk : PositiveH K) (he : K = φ H + Z + W) (hz : ∀ A, Commute Z (φ A))
    {L : ℝ} (hw : ‖W‖ ≤ L) (x : F) : energy (φ H) x ≤ energy K x + 2*L*‖x‖^2 := by
  have hu (y : F) := (energy_norm W y).trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  have hh (i : Idx E) :
      -(L*‖φ (resetOp h v i) x‖^2) ≤ energy Z (φ (resetOp h v i) x) := by
    have hn := hk.2 (φ (resetOp h v i) x)
    rw [he,split_energy,show energy (φ H) (φ (resetOp h v i) x) = 0 by
      rw [energy,← eval_mul,reset_zero h hg]; simp] at hn
    linarith [(abs_le.mp (hu (φ (resetOp h v i) x))).2]
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_neg_distrib,← Finset.mul_sum,reset_mass h hv,reset_energy h hv hz] at hl
  rw [he,split_energy]
  linarith [(abs_le.mp (hu x)).1]

end Holsm
