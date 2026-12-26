module

public import Holsm.Multiplier

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}

def diag (h : IsSelfAdjoint H) (f : ℝ → ℂ) : Op E := ∑ i, f (ev h i) • line h i

def spect (h : IsSelfAdjoint H) (x : E) (f : ℝ → ℝ) : ℝ :=
  ∑ i, f (ev h i) * ‖⟪basisH h i,x⟫_ℂ‖^2

lemma diag_inner (h : IsSelfAdjoint H) (f : ℝ → ℂ) (x : E) (i : Idx E) :
    ⟪basisH h i,diag h f x⟫_ℂ = f (ev h i)*⟪basisH h i,x⟫_ℂ := by
  simp [diag,sum_apply,smul_apply,line_apply,
    OrthonormalBasis.inner_eq_ite]

lemma diag_mul (h : IsSelfAdjoint H) (f g : ℝ → ℂ) :
    diag h f * diag h g = diag h (fun z => f z * g z) := by
  ext x
  apply basis_ext h
  intro i
  rw [eval_mul,diag_inner,diag_inner,diag_inner,mul_assoc]

lemma diag_const (h : IsSelfAdjoint H) (z : ℂ) : diag h (fun _ => z) = z • 1 := by
  rw [diag,← Finset.smul_sum,line_sum]

lemma diag_add (h : IsSelfAdjoint H) (f g : ℝ → ℂ) :
    diag h (fun z => f z + g z) = diag h f + diag h g := by
  simp [diag,add_smul,Finset.sum_add_distrib]

lemma diag_sub (h : IsSelfAdjoint H) (f g : ℝ → ℂ) :
    diag h (fun z => f z - g z) = diag h f - diag h g := by
  simp [diag,sub_smul,Finset.sum_sub_distrib]

lemma diag_star (h : IsSelfAdjoint H) (f : ℝ → ℂ) :
    star (diag h f) = diag h (fun z => conj (f z)) := by
  simp only [diag,star_sum,star_smul,Complex.star_def,line_star]

lemma diag_real (h : IsSelfAdjoint H) (f : ℝ → ℝ) :
    star (diag h (fun z => (f z : ℂ))) = diag h (fun z => (f z : ℂ)) := by
  rw [diag_star]; simp

lemma diag_self (h : IsSelfAdjoint H) : diag h (fun z => (z:ℂ)) = H := by
  ext x
  apply basis_ext h
  intro i
  have he : ⟪H (basisH h i),x⟫_ℂ = ⟪basisH h i,H x⟫_ℂ := h.isSymmetric _ _
  rw [diag_inner,← he,apply_basis,inner_smul_left,Complex.conj_ofReal]

lemma diag_eig (h : IsSelfAdjoint H) (f : ℝ → ℂ) (hx : H x = (e:ℂ) • x) :
    diag h f x = f e • x := by
  apply basis_ext h
  intro i
  rw [diag_inner,inner_smul_right]
  by_cases he : ev h i = e
  · rw [he]
  rw [level_orth h (apply_basis h i) hx he,mul_zero,mul_zero]

lemma diag_norm (h : IsSelfAdjoint H) (f : ℝ → ℂ) (x : E) :
    ‖diag h f x‖^2 = spect h x (fun z => ‖f z‖^2) := by
  rw [← (basisH h).sum_sq_norm_inner_right]
  simp only [spect,diag_inner,norm_mul,mul_pow]

lemma diag_bound {C : ℝ} (h : IsSelfAdjoint H) (hc : 0 ≤ C)
    (hf : ∀ i, ‖f (ev h i)‖ ≤ C) : ‖diag h f‖ ≤ C := by
  refine (diag h f).opNorm_le_bound hc fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [diag_norm,mul_pow,← (basisH h).sum_sq_norm_inner_right x,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hf i) _) (sq_nonneg _)

lemma diag_energy (h : IsSelfAdjoint H) (f : ℝ → ℂ) (x : E) :
    energy (diag h f) x = spect h x (fun z => (f z).re) := by
  rw [energy,diag,sum_apply,inner_sum,Complex.re_sum,spect]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply,line_apply,inner_smul_right,inner_smul_right,
    ← inner_conj_symm x (basisH h i)]
  simp only [Complex.mul_conj,← Complex.sq_norm,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

lemma h_energy (h : IsSelfAdjoint H) (x : E) : energy H x = spect h x id := by
  change energy H x = spect h x (fun z => z)
  simpa only [diag_self,Complex.ofReal_re] using diag_energy h (fun z => (z:ℂ)) x

lemma diag_osc (h : IsSelfAdjoint H) (t : ℝ) :
    diag h (fun z => phase z t) = rot H t := by
  apply mult_ext h
  intro i j
  rw [diag_eig h _ (apply_basis h j),rot_eig (apply_basis h j)]

lemma diag_mult_zero (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E)
    (hx : H x = 0) : mult h f r A x = diag h (fun z => f (z/r)) (A x) := by
  apply basis_ext h
  intro i
  have h0 : H x = ((0:ℝ):ℂ) • x := by simp [hx]
  rw [mult_elem h _ _ _ h0 (apply_basis h i),diag_inner,sub_zero]

lemma diag_commute (h : IsSelfAdjoint H) (hu : Commute U H) (f : ℝ → ℂ) :
    Commute U (diag h f) := by
  have he (i : Idx E) : H (U (basisH h i)) = (ev h i:ℂ) • U (basisH h i) := by
    rw [← eval_mul,← hu.eq,eval_mul,apply_basis,map_smul]
  apply mult_ext h
  intro i j
  rw [eval_mul,eval_mul,diag_eig h f (apply_basis h j),diag_eig h f (he j),map_smul]

lemma spect_le (h : PositiveH H) (x : E) {u v : ℝ → ℝ}
    (hc : ∀ t : ℝ, 0 ≤ t → u t ≤ v t) : spect h.1 x u ≤ spect h.1 x v :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc _ (h.nonneg i)) (sq_nonneg _)

lemma spect_add (h : IsSelfAdjoint H) (x : E) (u v : ℝ → ℝ) :
    spect h x (fun t => u t + v t) = spect h x u + spect h x v := by
  simp only [spect,add_mul,Finset.sum_add_distrib]

lemma spect_mul (h : IsSelfAdjoint H) (x : E) (u : ℝ → ℝ) (b : ℝ) :
    spect h x (fun t => b * u t) = b * spect h x u := by
  simp only [spect,mul_assoc,Finset.mul_sum]

lemma spect_const (h : IsSelfAdjoint H) (x : E) (c : ℝ) :
    spect h x (fun _ => c) = c*‖x‖^2 := by
  simp only [spect,← Finset.mul_sum,OrthonormalBasis.sum_sq_norm_inner_right]

lemma spect_zero (h : IsSelfAdjoint H) (x : E) : spect h x (fun _ => 0) = 0 := by
  simp only [spect_const,zero_mul]

lemma diag_map {I : Set ℝ} (h : IsSelfAdjoint H) (f : ℝ → ℂ)
    (ht : ∀ i, ev h i ∉ I → f (ev h i) = 0) (x : E) : diag h f x ∈ levels H I := by
  exact levels_of_orth h fun i hi => by rw [diag_inner,ht _ hi,zero_mul]

end Holsm
