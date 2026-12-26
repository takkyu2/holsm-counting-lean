module

public import Holsm.Neumann

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

def center : ℝ := 1 - (1 + Real.exp (-1)^2)/4
def satellite : ℝ := Real.exp (-1)/4

lemma residual_formula (z : ℝ) :
    (residual z:ℂ) = (center:ℂ) + satellite * phase z 1 + satellite * phase z (-1) := by
  have he : ((1+(z:ℂ)^2)* ↑(lorentz z)) =
      (1 - Complex.exp (-1)*phase z 1) * (1 - Complex.exp (-1)*phase z (-1)) := by
    rw [lorentz_cast,← eta_eq,show phase z (-1) = phase (-z) 1 by simp [phase],← eta_eq]
    rw [Complex.ofReal_neg]
    linear_combination (z:ℂ)^2 * eta z * eta (-z) * Complex.I_sq
  have h₀ : phase z 1 * phase z (-1) = 1 := by rw [← phase_add,add_neg_cancel,phase_zero]
  unfold residual center satellite
  push_cast
  rw [he]
  linear_combination -Complex.exp (-1)^2 / 4 * h₀

lemma residual_unit : 0 ≤ center ∧ 0 ≤ satellite ∧ center+satellite+satellite ≤ 15/16 := by
  have hl : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hr := Real.exp_pos (-1)
  unfold center satellite
  refine ⟨by nlinarith,by positivity,?_⟩
  nlinarith

/-- The residual is a positive combination of three time translates. -/
lemma residual_contract : timeBound (fun z => (residual z:ℂ)) 1 (15/16) 0 := by
  intro V _ _ _ ι _ x v M N hm hn hM hN
  have hu : ‖∑ i, v i‖ ≤ M := by simpa [phase_zero] using hM 0 (by norm_num)
  have hh (a : ℝ) (ha : 0 ≤ a) {z : ι → V} (hz : ‖∑ i, z i‖ ≤ M) :
      ‖(a:ℂ) • ∑ i, z i‖ ≤ a*M := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hz ha
  obtain ⟨hc,hs,hb⟩ := residual_unit
  simp only [residual_formula,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,
    zero_mul,add_zero]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (hh center hc hu) (hh satellite hs (hM 1 (by norm_num)))))
      (hh satellite hs (hM (-1) (by norm_num)))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hb hm]

lemma compact_product {f g : ℝ → ℂ} {T U C D : ℝ}
    (hf : timeBound f T C 0) (hg : timeBound g U D 0) (hd : 0 ≤ D) :
    timeBound (fun z => f z * g z) (T+U) (C*D) 0 := by
  intro V _ _ _ ι _ x v M N hm hn hM hN
  simp only [mul_smul,zero_mul,add_zero,mul_assoc]
  apply hf.localOnly x (fun i => g (x i) • v i) (by positivity)
  intro t h
  simp_rw [smul_comm _ (g _)]
  apply hg.localOnly x (fun i => phase (x i) t • v i) hm
  intro u h'
  simp only [← mul_smul,← phase_add]
  exact hM _ ((abs_add_le ..).trans (by linarith))

def increment (n : ℕ) (z : ℝ) := approxKernel (n+1) z - approxKernel n z

lemma increment_time : ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ n : ℕ,
    timeBound (fun z => (increment n z:ℂ)) (T+n) (C*(15/16)^n) 0 := by
  have base : finiteTime (fun z => (increment 0 z:ℂ)) := by
    simpa only [increment,Complex.ofReal_sub] using (approx_time (0+1)).sub (approx_time 0)
  obtain ⟨T,C,ht,hc,h⟩ := base
  refine ⟨T,C,ht,hc,?_⟩
  intro n
  induction n with
  | zero => rw [Nat.cast_zero,add_zero,pow_zero,mul_one]; exact h
  | succ n ih =>
    have he : (fun z => (increment (n+1) z:ℂ)) =
        fun z => (increment n z:ℂ) * (residual z:ℂ) := by
      funext z
      rw [increment,increment,approx_step (n+1) z,approx_step n z]
      push_cast;ring
    rw [he,Nat.cast_succ,← add_assoc,pow_succ,← mul_assoc]
    apply compact_product (f:=fun z => (increment n z:ℂ)) (T:=T+n) (C:=C*(15/16)^n)
      (D:=15/16) (U:=1) (g:=fun z => (residual z:ℂ))
    · exact ih
    · exact residual_contract
    · norm_num

lemma approx_tendsto (z : ℝ) :
    Tendsto (fun n => approxKernel n z) atTop (𝓝 (kernel z)) := by
  have h := residual_bounds z
  simpa [approxKernel] using (tendsto_const_nhds (x:=(1:ℝ)) |>.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.1 (h.2.trans_lt (by norm_num)))).const_mul (kernel z)

end Ward

end Holsm
