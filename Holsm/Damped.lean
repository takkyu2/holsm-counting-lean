module

public import Holsm.Packet

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Truncating a one-sided exponential leaves the squared Lorentzian
response comparable at every frequency, including far from the origin. -/
def eta (x : ℝ) : ℂ := ∫ t in (0:ℝ)..1, Complex.exp (-↑t) * phase x t

lemma phase_deriv (x t : ℝ) : HasDerivAt (phase x) ((↑x * Complex.I) * phase x t) t := by
  have ht : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hh := ((ht.const_mul (x:ℂ)).mul_const Complex.I).cexp
  unfold phase
  simpa [mul_comm] using (show HasDerivAt _ _ t from hh)

lemma eta_eq (x : ℝ) : (1 - ↑x * Complex.I) * eta x =
    1 - Complex.exp (-1) * phase x 1 := by
  let F (t : ℝ) := Complex.exp (-↑t) * phase x t
  have h (t : ℝ) : HasDerivAt F ((↑x*Complex.I-1)*F t) t := by
    have ht : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert ht.neg.cexp.mul (phase_deriv x t) using 1
    simp only [F,Pi.neg_apply]
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => h t) ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hh
  change (↑x*Complex.I-1)*eta x = F 1-F 0 at hh
  simp only [F,Complex.ofReal_one,Complex.ofReal_zero,neg_zero,Complex.exp_zero,
    phase_zero,one_mul] at hh
  linear_combination -hh

lemma eta_time : timeBound eta 1 1 0 := by
  intro V _ _ _ ι _ x v M N hm hn hM hN
  let F (i : ι) (t : ℝ) := (Complex.exp (-↑t) * phase (x i) t) • v i
  have h (i : ι) : Continuous (F i) := by unfold F phase; fun_prop
  have hi : ∫ t in (0:ℝ)..1, ∑ i, F i t = ∑ i, eta (x i) • v i := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable _ _)]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_smul_const _ _
  rw [← hi,one_mul,zero_mul,add_zero]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M) ?_).trans_eq (by norm_num)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  simp only [F,mul_smul,← Finset.smul_sum,norm_smul,Complex.norm_exp,Complex.neg_re,
    Complex.ofReal_re]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))).trans
    (hM t (by rw [abs_of_pos ht.1]; exact ht.2))

lemma eta_finite : finiteTime eta := ⟨1,1,by norm_num,by norm_num,eta_time⟩

lemma eta_conj (x : ℝ) : eta (-x) = conj (eta x) := by
  have hn : 1 - ↑(-x) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  apply mul_left_cancel₀ hn
  rw [eta_eq]
  simpa [phase,← Complex.exp_conj] using (congrArg conj (eta_eq x)).symm

lemma x_eta_finite : finiteTime (fun x => (x:ℂ) * eta x) := by
  have h := (eta_finite.sub ((finiteTime.const 1).sub
    ((finiteTime.osc 1).scale (Complex.exp (-1))))).scale (-Complex.I)
  convert h using 1
  funext x
  rw [← eta_eq]
  linear_combination (x:ℂ) * eta x * Complex.I_sq

lemma eta_norm (x : ℝ) :
    1/4 ≤ (1 + x^2) * ‖eta x‖^2 ∧ (1+x^2)*‖eta x‖^2 ≤ 4 := by
  have he : ‖Complex.exp (-1) * phase x 1‖ ≤ 1/2 := by
    rw [norm_mul,Complex.norm_exp,Complex.neg_re,Complex.one_re,Real.exp_neg,phase_norm,mul_one,
      inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hh : 1+x^2 = ‖(1:ℂ) - ↑x * Complex.I‖^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,sq]
  rw [hh,← mul_pow,← norm_mul,eta_eq]
  have hu := norm_sub_le (1:ℂ) (Complex.exp (-1) * phase x 1)
  have hl := norm_sub_norm_le (1:ℂ) (Complex.exp (-1) * phase x 1)
  rw [norm_one] at hu hl
  constructor <;> nlinarith

def lorentz (z : ℝ) : ℝ := ‖eta z‖^2

def jet (z : ℝ) : ℂ := (z:ℂ) * eta z * eta z

def major (z : ℝ) : ℂ := (z:ℂ) * lorentz z

/-- The asymmetry of the second factor singles out *one* of the
two signs of energy, without assuming any reflection symmetry. -/
def minor (ε z : ℝ) : ℝ :=
  z * (z - ε * (1+z^2)) * (1+z)^2 * lorentz z ^ 3

lemma lorentz_cast (x : ℝ) : (lorentz x : ℂ) = eta x * eta (-x) := by
  rw [eta_conj,Complex.mul_conj,← Complex.sq_norm]
  simp only [lorentz,Complex.ofReal_pow]

lemma lorentz_even (x : ℝ) : lorentz (-x) = lorentz x := by
  simp [lorentz,eta_conj]

lemma lorentz_nonneg (x : ℝ) : 0 ≤ lorentz x := sq_nonneg _

lemma lorentz_time : finiteTime (fun x => (lorentz x : ℂ)) := by
  simp only [lorentz_cast]
  exact eta_finite.mul eta_finite.flip

lemma jet_time : finiteTime jet := x_eta_finite.mul eta_finite

lemma major_time : finiteTime major := by
  change finiteTime (fun x => major x)
  simp only [major,lorentz_cast,← mul_assoc]
  exact x_eta_finite.mul eta_finite.flip

lemma x_jet_time : finiteTime (fun x => (x:ℂ) * jet x) := by
  convert x_eta_finite.mul x_eta_finite using 1
  funext x
  unfold jet
  ring

lemma minor_time (ε : ℝ) : finiteTime (fun x => (minor ε x : ℂ)) := by
  have h₂ : finiteTime (fun x => (x:ℂ)^2 * (lorentz x : ℂ)) := by
    convert (x_eta_finite.mul x_eta_finite.flip).scale (-1) using 1
    funext x
    rw [lorentz_cast,Complex.ofReal_neg]
    ring
  have h₃ := (major_time.sub ((lorentz_time.add h₂).scale ε))
  have h₄ := lorentz_time.add ((major_time.scale 2).add h₂)
  convert (major_time.mul h₃).mul h₄ using 1
  funext x
  simp only [minor,major]
  push_cast
  ring

end Holsm
