module

public import Holsm.Quadratic

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H A B : Op E} {r : ℝ} {x : E}

namespace Ward

def w (r z : ℝ) := z/(1+(z/r)^2)

lemma vector (h : PositiveH H) (hr : r ∈ Ioc (0:ℝ) 1) (y z : E) :
    |r^2*(spect h.1 y (w r) - energy H y) + spect h.1 (H y-z) (w r)| ≤
      2*(‖y‖*‖z‖) + ‖z‖^2 := by
  have h₀ := hr.1
  have hh (b : ℝ) (hb : 0 ≤ b) (a c : ℂ) :
      |r^2*(w r b * ‖a‖^2 - b*‖a‖^2) + w r b * ‖(b:ℂ)*a-c‖^2| ≤
      2*(‖a‖*‖c‖) + ‖c‖^2 := by
    have hw : 0 ≤ w r b := div_nonneg hb (by positivity)
    have hw₁ : w r b ≤ 1 := by
      rw [w,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1-b/r),le_div_self hb hr.1 hr.2]
    have hw₂ : w r b * b ≤ 1 := by
      rw [w,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ hb (le_div_self hb hr.1 hr.2) 2]
    have he : r^2*(w r b * ‖a‖^2 - b*‖a‖^2) =
        -(w r b * ‖(b:ℂ)*a‖^2) := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,w]
      field_simp
      ring
    rw [he,neg_add_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left (norm_sq_diff ..) hw).trans ?_
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add (norm_sub_le ..) le_rfl) (norm_nonneg _)) hw).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_right hw₂ (by positivity : 0 ≤ ‖a‖*‖c‖),
      mul_le_mul_of_nonneg_right hw₁ (sq_nonneg ‖c‖)]
  have he (i : Idx E) : ⟪basisH h.1 i,H y-z⟫_ℂ =
      (ev h.1 i:ℂ)*⟪basisH h.1 i,y⟫_ℂ-⟪basisH h.1 i,z⟫_ℂ := by
    have eh : ⟪H (basisH h.1 i),y⟫_ℂ = ⟪basisH h.1 i,H y⟫_ℂ := h.1.isSymmetric _ _
    rw [inner_sub_right,← eh,apply_basis,inner_smul_left,Complex.conj_ofReal]
  rw [h_energy h.1]
  simp only [spect,id_eq,he,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ =>
    hh _ (h.nonneg i) _ _).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,(basisH h.1).sum_sq_norm_inner_right]
  gcongr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (by
    rw [(basisH h.1).sum_sq_norm_inner_right,(basisH h.1).sum_sq_norm_inner_right,mul_pow])

def error (H A : Op E) (x : E) := 3*(‖A x‖*‖A (H x)‖) + ‖A (H x)‖^2

lemma single (h : PositiveH H) (hr : r ∈ Ioc (0:ℝ) 1) (A : Op E) (x : E) :
    |r^2*(spect h.1 (A x) (w r) - (energy H (A x) - (⟪A x,A (H x)⟫_ℂ).re)) +
      spect h.1 (bracket H A x) (w r)| ≤ error H A x := by
  have hh := vector h hr (A x) (A (H x))
  have hz : |(⟪A x,A (H x)⟫_ℂ).re| ≤ ‖A x‖*‖A (H x)‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)
  have hb : |r^2*(⟪A x,A (H x)⟫_ℂ).re| ≤ ‖A x‖*‖A (H x)‖ := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.1.le hr.2)).trans hz
  unfold error
  rw [bracket,sub_apply,eval_mul,eval_mul,abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

/-- Finite-dimensional continuity equation with the diamagnetic term.
The error is zero for any bottom vector. -/
theorem identity (h : PositiveH H) (hr : r ∈ Ioc (0:ℝ) 1) (A : Op E) (x : E) :
    |r^2*(response h.1 r A x - energy (bracket (star A) (bracket H A)) x) +
      response h.1 r (bracket H A) x| ≤ error H A x + error H (star A) x := by
  have he : star (bracket H A) = -bracket H (star A) := by
    rw [bracket,bracket,star_sub,star_mul,star_mul,h.1.star_eq,neg_sub]
  have hv (y : E) : spect h.1 (-y) (w r) = spect h.1 y (w r) := by simp [spect]
  have a := abs_le.mp (single h hr A x)
  have b := abs_le.mp (single h hr (star A) x)
  unfold response
  rw [contact_expansion h,he,neg_apply]
  change |r^2*(spect h.1 (A x) (w r) + spect h.1 (star A x) (w r) - _) +
    (spect h.1 _ (w r) + spect h.1 _ (w r))| ≤ _
  rw [hv,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma sum_error (H : Op E) {A : G → Op E} {D : ℝ} (hh : ∀ i, ‖A i‖ ≤ D)
    (hd : 0 ≤ D) (hx : ‖x‖ = 1) :
    ∑ p : AddChar G ℂ, error H (four p A) x ≤
      vol G * (3*(D*(D*‖H x‖)) + (D*‖H x‖)^2) := by
  have he (i) (z : E) : ‖A i z‖ ≤ D*‖z‖ :=
    ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hh _) (norm_nonneg _))
  have hu (i) : ‖A i x‖ ≤ D := by simpa [hx] using he i x
  simp only [error,Finset.sum_add_distrib,← Finset.mul_sum,four_act, sq]
  exact (add_le_add (mul_le_mul_of_nonneg_left (cross_four hu (fun i => he i (H x))
      hd (by positivity)) (by norm_num : (0:ℝ) ≤ 3)) (cross_four (fun i => he i (H x))
        (fun i => he i (H x)) (by positivity) (by positivity))).trans_eq (by ring)

end Ward

end Holsm
