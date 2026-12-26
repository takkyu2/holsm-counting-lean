module

public import Holsm.Quotient

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Metric Real

namespace Holsm

variable {f : ℂ → ℂ} {K r M B : ℝ}

/-- For fixed positive frequency the one-sided response need not be even.
Localize on a *translated* diameter with a cubic weight. -/
lemma cap_cubic (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hk : 1 ≤ K) (hm : 0 ≤ M) (hr : 0 < r) (hs : 1/K ≤ r)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M*r^3*exp K)
    (hx : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M*(r+|x|)^3)
    {w : ℂ} (hw : ‖w‖ ≤ 1/K) (hi : 0 ≤ w.im) : ‖f w‖ ≤ 64*M*exp 3*r^3 := by
  have hK : 0 < K := by linarith
  let g := fun z => f z / pole r z ^ 3
  have hp (z : ℂ) (hz : z ∈ cap) : 0 < ‖pole r z‖ :=
    hr.trans_le (pole_lower (in_cap.mp hz).2)
  have hg : DifferentiableOn ℂ g cap :=
    (hf.mono inter_subset_left).div (by unfold pole; fun_prop)
      (fun z hz => pow_ne_zero _ (norm_pos_iff.mp (hp z hz)))
  have ga (z : ℂ) (hz : z ∈ cap) : ‖g z‖ ≤ 8*M*exp K := by
    have hl : r ≤ ‖pole r z‖ := pole_lower (in_cap.mp hz).2
    unfold g
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hp z hz) _)]
    refine (ha z (in_cap.mp hz).1).trans ?_
    rw [mul_right_comm M]
    gcongr; linarith
  have gr (x : ℝ) (h : |x| ≤ 1) : ‖g x‖ ≤ 8*M := by
    have h₁ : r ≤ ‖pole r x‖ := pole_lower (by simp)
    have h₂ : |x| ≤ ‖pole r x‖ := by simpa [pole] using Complex.abs_im_le_norm (pole r x)
    unfold g
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hr.trans_le h₁) _)]
    refine (hx x h).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show r+|x| ≤ 2*‖pole r x‖ by linarith) 3) hm).trans_eq
      (by ring))
  have h₁ := hw.trans (div_le_self zero_le_one hk)
  have hb : (barrier w).re ≤ 3*‖w‖ := by
    rw [barrier_re]
    nlinarith [Complex.im_le_norm w,sq_nonneg w.im,norm_nonneg w]
  have hw' := in_cap.mpr ⟨h₁,hi⟩
  have h₂ : ‖g w‖ ≤ 8*M * exp 3 := by
    refine (cap_bounded hg hk (by positivity) ga gr hw').trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hb hK.le).trans (by linarith [(le_div_iff₀ hK).mp hw])
  unfold g at h₂
  rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (hp w hw') _)] at h₂
  exact h₂.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (pole_upper hr (hw.trans hs)) 3) (by positivity)).trans_eq (by ring))

lemma cubic_near (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hk : 1 ≤ K) (hm : 0 ≤ M) (hr : 0 < r) (hs : 1/K ≤ r)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z‖ ≤ M*r^3*exp K)
    (hx : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ M*(r+|x|)^3)
    {w : ℂ} (hw : ‖w‖ ≤ 1/K) : ‖f w‖ ≤ 64*M*exp 3*r^3 := by
  rcases le_total 0 w.im with hi|hi
  · exact cap_cubic hf hk hm hr hs ha hx hw hi
  have hf' : DifferentiableOn ℂ (fun z => f (-z)) (closedBall 0 1) :=
    hf.comp (differentiableOn_id.neg) (by intro z hz; simpa using hz)
  have hh (x : ℝ) (h : |x| ≤ 1) : ‖f (-(x:ℂ))‖ ≤ M*(r+|x|)^3 := by
    simpa using hx (-x) (by simpa using h)
  simpa using cap_cubic hf' hk hm hr hs (fun z hz => ha (-z) (by simpa using hz))
    hh (w:=-w) (by simpa using hw) (by simpa using hi)

lemma disk_move (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖f w - f 0‖ ≤ (2*M/r) * ‖w‖ := by
  rw [← slope_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact slope_bound hf hr (fun z hz => (norm_sub_le ..).trans
    (by linarith [h z hz.le,h 0 (by simpa using hr.le)])) hw

lemma axis_flat (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hr : 0 < r)
    (h : ∀ x : ℝ, |x| ≤ r → ‖f x‖ ≤ M*x^2) : f 0 = 0 ∧ dslope f 0 0 = 0 := by
  have hz : f 0 = 0 := norm_le_zero_iff.mp (by simpa using h 0 (by simpa using hr.le))
  refine ⟨hz,norm_le_zero_iff.mp ?_⟩
  have ht := (slope_disk hf hr).continuousOn.continuousAt (closedBall_mem_nhds 0 hr)
  have hl : Tendsto (fun x : ℝ => ‖dslope f 0 x‖) (𝓝[>] 0) (𝓝 ‖dslope f 0 0‖) := by
    exact ht.norm.tendsto.comp ((by simpa using Complex.continuous_ofReal.tendsto (0:ℝ) :
      Tendsto Complex.ofReal (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
  have hu : Tendsto (fun x : ℝ => M*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      (show Tendsto (fun x : ℝ => M*x) (𝓝 0) (𝓝 (M*0)) from (continuous_const.mul continuous_id).tendsto _))
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx
  have hp := hx.1
  rw [slope_eq _ (by exact_mod_cast hp.ne'),hz,sub_zero,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  exact (h x (by rw [abs_of_pos hp]; exact hx.2.le)).trans_eq (by ring)

lemma odd_disk (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hr : 0 < r)
    (h0 : f 0 = 0) (hh : dslope f 0 0 = 0)
    (h : ∀ z : ℂ, ‖z‖ ≤ r → ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖f w - f (-w)‖ ≤ 4*M/r^3 * ‖w‖^3 := by
  have h₁ := disk_move (second_disk hf hr) hr (fun z hz => second_bound hf hr h0 hh h hz) hw
  have h₂ := disk_move (second_disk hf hr) hr (fun z hz => second_bound hf hr h0 hh h hz)
    (w:=-w) (by simpa using hw)
  rw [norm_neg] at h₂
  have he := norm_sub_le_norm_sub_add_norm_sub (second f w) (second f 0) (second f (-w))
  rw [norm_sub_rev (second f 0)] at he
  rw [← second_mult h0 hh w,← second_mult h0 hh (-w),neg_sq,← sub_mul,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_right (he.trans (add_le_add h₁ h₂)) (sq_nonneg _)).trans_eq (by ring)

end Holsm
