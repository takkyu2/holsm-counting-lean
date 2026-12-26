module

public import Holsm.Levels

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι] {A B : ι → Op E} {R S : ℝ} {x : E}

/-- The same recurrence controls the forward and reverse iterations. -/
def weight (A : ι → Op E) (x : E) : ℝ := ∑ i, ‖A i x‖^2

def rowBound (A : ι → Op E) (R : ℝ) : Prop :=
  ∀ i, ∑ j, ‖bracket (A i) (star (A j))‖ ≤ R

def gram (A : ι → Op E) (x : E) : E := ∑ i, star (A i) (A i x)

omit [FiniteDimensional ℂ E] in
lemma weight_nonneg (A : ι → Op E) (x : E) : 0 ≤ weight A x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gram_form (A : ι → Op E) (x y : E) :
    (⟪x,gram A y⟫_ℂ).re = ∑ i, (⟪A i x,A i y⟫_ℂ).re := by
  simp only [gram,inner_sum,star_eq_adjoint,adjoint_inner_right,Complex.re_sum]

lemma gram_diag (A : ι → Op E) (x : E) : (⟪x,gram A x⟫_ℂ).re = weight A x := by
  rw [gram_form,weight]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜:=ℂ) _

lemma comm_sym (U V : Op E) :
    ‖bracket U (star V)‖ = ‖bracket V (star U)‖ := by
  rw [← norm_star (bracket U _)]
  simp only [bracket,star_sub,star_mul,star_star]

lemma rowBound.adj (ha : rowBound A R) : rowBound (star A) R := by
  intro i
  have he (j : ι) : bracket (star A i) (star (star A j)) = -bracket (A j) (star (A i)) := by
    simp [bracket]
  simp only [he,norm_neg,comm_sym _ (A i)]
  exact ha i

omit [FiniteDimensional ℂ E] in
lemma re_inner_le (x y : E) : (⟪x,y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm ..)

lemma interchange (U V : Op E) (x : E) :
    (⟪U x,U (star V (V x))⟫_ℂ).re ≤
      (‖V (U x)‖^2 + ‖U (V x)‖^2) / 2 + ‖bracket U (star V)‖ * (‖U x‖^2 + ‖V x‖^2) / 2 := by
  have he : U (star V (V x)) = star V (U (V x)) + bracket U (star V) (V x) := by
    simp [bracket]
  rw [he,inner_add_right,Complex.add_re]
  apply add_le_add
  · rw [star_eq_adjoint,adjoint_inner_right]
    exact (re_inner_le ..).trans (by nlinarith [sq_nonneg (‖V (U x)‖ - ‖U (V x)‖)])
  · refine (re_inner_le ..).trans ((mul_le_mul_of_nonneg_left
      ((bracket U (star V)).le_opNorm _) (norm_nonneg _)).trans ?_)
    nlinarith [mul_nonneg (norm_nonneg (bracket U (star V))) (sq_nonneg (‖U x‖ - ‖V x‖))]

lemma gram_square (ha : rowBound A R) (x : E) :
    ‖gram A x‖^2 ≤ (∑ i, weight A (A i x)) + R * weight A x := by
  have hs (f : ι → ι → ℝ) :
      ∑ i, ∑ j, (f i j + f j i) / 2 = ∑ i, ∑ j, f i j := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j => f j i)]
    ring
  have hr : ∑ i, ∑ j, ‖bracket (A i) (star (A j))‖ * ‖A i x‖^2 ≤ R * weight A x := by
    simp only [← Finset.sum_mul,weight,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
  have h0 : ‖gram A x‖^2 = ∑ i, ∑ j, (⟪A i x,A i (star (A j) (A j x))⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
    change (⟪gram A x,gram A x⟫_ℂ).re = _
    rw [gram_form]
    simp only [gram,map_sum,sum_inner,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      inner_re_symm (𝕜:=ℂ) _ _
  rw [h0]
  refine le_trans ?_ (add_le_add le_rfl hr)
  unfold weight
  rw [← hs (fun i j => ‖A j (A i x)‖^2), ← hs (fun i j => ‖bracket (A i) (star (A j))‖ * ‖A i x‖^2)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [comm_sym (A j) (A i), ← mul_add]
  exact interchange _ _ _

lemma gram_cs (ha : rowBound A R) (x : E) :
    weight A x ^ 2 ≤ ‖x‖^2 * ((∑ i, weight A (A i x)) + R * weight A x) := by
  have h1 := re_inner_le x (gram A x)
  rw [gram_diag] at h1
  refine (pow_le_pow_left₀ (weight_nonneg ..) h1 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (gram_square ha x) (sq_nonneg _)

lemma gram_tangent (ha : rowBound A R) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    (2*t-R)*weight A x - t^2*‖x‖^2 ≤ ∑ i, weight A (A i x) := by
  have h1 := re_inner_le x (gram A x)
  rw [gram_diag] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 ht,gram_square ha x,sq_nonneg (t*‖x‖-‖gram A x‖)]

end Holsm
