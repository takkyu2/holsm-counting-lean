module

public import Holsm.Barrier

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Metric Real

namespace Holsm

variable {f : ℂ → ℂ} {R M : ℝ}

lemma slope_disk (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hr : 0 < R) :
    DifferentiableOn ℂ (dslope f 0) (closedBall 0 R) :=
  (Complex.differentiableOn_dslope (closedBall_mem_nhds _ hr)).mpr hf

lemma slope_eq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    dslope f 0 z = (f z - f 0) / z := by
  rw [dslope_of_ne f hz,slope_def_field,sub_zero]

lemma slope_bound (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hr : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖f z - f 0‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖dslope f 0 z‖ ≤ M/R := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=closedBall (0:ℂ) R) isBounded_closedBall
    (DifferentiableOn.diffContOnCl (by rw [isClosed_closedBall.closure_eq]; exact slope_disk hf hr)) ?_ (subset_closure (by simpa using hz))
  intro w hw
  have he : ‖w‖ = R := by simpa using (frontier_closedBall_subset_sphere hw)
  have hn : w ≠ 0 := norm_pos_iff.mp (he.symm ▸ hr)
  rw [slope_eq _ hn,norm_div,he]
  exact div_le_div_of_nonneg_right (h w he) hr.le

lemma slope_mul (f : ℂ → ℂ) (z : ℂ) :
    dslope f 0 z * z = f z - f 0 := by
  by_cases h : z = 0
  · simp [h]
  rw [slope_eq f h,div_mul_cancel₀ _ h]

def second (f : ℂ → ℂ) := dslope (dslope f 0) 0

lemma second_disk (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hr : 0 < R) :
    DifferentiableOn ℂ (second f) (closedBall 0 R) :=
  slope_disk (slope_disk hf hr) hr

lemma second_mult (hf : f 0 = 0) (hh : dslope f 0 0 = 0) (z : ℂ) :
    second f z * z^2 = f z := by
  rw [second,sq,← mul_assoc,slope_mul,hh,sub_zero,slope_mul,hf,sub_zero]

lemma even_second (hf : DifferentiableOn ℂ f (closedBall 0 1)) (he : ∀ z, f (-z) = f z)
    (h0 : f 0 = 0) : ∀ z, second f (-z) = second f z := by
  have hh : dslope f 0 0 = 0 := by rw [dslope_same]; exact (even_deriv hf he).deriv
  intro z
  by_cases hz : z = 0
  · simp [hz]
  apply mul_right_cancel₀ (pow_ne_zero 2 hz)
  nth_rw 1 [← neg_sq z]
  rw [second_mult h0 hh,second_mult h0 hh,he]

lemma second_bound (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hr : 0 < R)
    (h0 : f 0 = 0) (hh : dslope f 0 0 = 0) (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖second f z‖ ≤ M / R / R := by
  apply slope_bound (slope_disk hf hr) hr _ hz
  intro w hw
  rw [hh,sub_zero]
  exact slope_bound hf hr (fun z hz => by rw [h0,sub_zero]; exact h z hz.le) hw.le

lemma second_unit (hf : DifferentiableOn ℂ f (closedBall 0 1)) (he : ∀ z, f (-z) = f z)
    (h0 : f 0 = 0) (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖second f z‖ ≤ M := by
  have hh : dslope f 0 0 = 0 := by rw [dslope_same]; exact (even_deriv hf he).deriv
  simpa using second_bound hf zero_lt_one h0 hh h hz

end Holsm
