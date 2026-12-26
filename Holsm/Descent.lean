module

public import Holsm.Frame

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι] {A B : ι → Op E} {R S : ℝ} {x : E}
variable {H : Op E} {a b e : ℝ}

/-- Buchholz-type bound, using only the lower spectral bound and a norm row sum. -/
lemma lowering_bound (h : PositiveH H) (ht : ∀ i, transfer H (A i) (Icc a b))
    (hrow : rowBound A R) (hr : 0 ≤ R) {n : ℕ} (he : e < n*a) (hx : x ∈ levels H (Iic e)) :
    weight (star A) x ≤ (n:ℝ) * R * ‖x‖^2 := by
  induction n generalizing x e with
  | zero =>
    rw [h.below (by simpa using he) hx]
    simp [weight]
  | succ n ih =>
    push_cast at he ⊢
    by_cases hz : weight (star A) x = 0
    · rw [hz]; positivity
    have hi : ∑ i, weight (star A) ((star A i) x) ≤ n * R * weight (star A) x := by
      unfold weight
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih (e:=e-a) (by linarith) ((ht i).down h.1 hx)
    have hs := (gram_cs hrow.adj x).trans (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl)
      (sq_nonneg _))
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (weight_nonneg _ _) (Ne.symm hz))
    exact (sq _).symm.le.trans (hs.trans_eq (by ring))

lemma lowering_uniform (h : PositiveH H) (ht : ∀ i, transfer H (A i) (Icc a b))
    (hrow : rowBound A R) (hr : 0 ≤ R) {n : ℕ} (he : e < n*a) (hx : x ∈ levels H (Iic e))
    (i : ι) : ‖star (A i) x‖^2 ≤ n * R * ‖x‖^2 :=
  le_trans (Finset.single_le_sum (f:=fun j => ‖star (A j) x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (lowering_bound h ht hrow hr he hx)

lemma raising_bound (h : PositiveH H) (ht : ∀ i, transfer H (A i) (Icc a b))
    (hrow : rowBound A R) (hr : 0 ≤ R) {n : ℕ} (he : e+b < n*a) (hx : x ∈ levels H (Iic e))
    (i : ι) : ‖A i x‖^2 ≤ n * R * ‖x‖^2 := by
  have hy : A i x ∈ levels H (Iic (e+b)) :=
    (ht i).maps (J:=Iic e) h.1 (fun _ hs _ hw => add_le_add hs hw.2) hx
  have hi := lowering_uniform h ht hrow hr he hy i
  have h1 : ‖A i x‖^2 ≤ ‖x‖ * ‖star (A i) (A i x)‖ := by
    have hh := re_inner_le x (star (A i) (A i x))
    rw [star_eq_adjoint,adjoint_inner_right] at hh
    rw [star_eq_adjoint,← inner_self_eq_norm_sq (𝕜:=ℂ)]
    exact hh
  by_cases hz : A i x = 0
  · rw [hz,norm_zero]; simpa using (show 0 ≤ (n:ℝ) * R * ‖x‖^2 by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  rw [← sq]
  refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (by ring)

end Holsm
