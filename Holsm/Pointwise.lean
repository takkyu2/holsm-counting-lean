module

public import Holsm.Damped

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

def maj (z : ℝ) : ℝ := z * lorentz z
def floorCoeff (M : ℝ) := 1/(32*M^2)

variable {z r s ε M : ℝ} {g : ℝ → ℂ}

lemma major_cast (z : ℝ) : major z = (maj z : ℂ) := by simp [major,maj]
lemma maj_odd (z : ℝ) : maj (-z) = -maj z := by simp [maj,lorentz_even]
lemma maj_pos (hz : 0 ≤ z) : 0 ≤ maj z := mul_nonneg hz (lorentz_nonneg _)
lemma maj_le (_hz : 0 ≤ z) : maj z ≤ 4 := by
  refine le_trans ?_ (eta_norm z).2
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (z-1)]) (lorentz_nonneg z)

lemma lorentz_spec (z : ℝ) :
    1/4 ≤ (1+z^2)*lorentz z ∧ (1+z^2)*lorentz z ≤ 4 := eta_norm z

lemma compare_kernel (hz : 0 ≤ z) : kernel z / 4 ≤ maj z ∧ maj z ≤ 4*kernel z := by
  obtain ⟨hl,hu⟩ := lorentz_spec z
  have h : 0 < 1+z^2 := by positivity
  unfold kernel maj
  rw [div_right_comm,div_le_iff₀ h,← mul_div_assoc,le_div_iff₀ h]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hz]
  · linarith only [mul_le_mul_of_nonneg_left hu hz]

lemma kernel_mono (hz : 0 ≤ z) (hr : 0 < r) (hs : r ≤ s) :
    r * kernel (z/r) ≤ s * kernel (z/s) := by
  have ht := hr.trans_le hs
  unfold kernel
  rw [← mul_div_assoc,mul_div_cancel₀ _ hr.ne',← mul_div_assoc s,mul_div_cancel₀ _ ht.ne']
  gcongr

lemma maj_mono (hz : 0 ≤ z) (hr : 0 < r) (hs : r ≤ s) :
    r * maj (z/r) ≤ 16 * (s * maj (z/s)) := by
  have ht := hr.trans_le hs
  linarith only [mul_le_mul_of_nonneg_left (compare_kernel (div_nonneg hz hr.le)).2 hr.le,
    mul_le_mul_of_nonneg_left (compare_kernel (div_nonneg hz ht.le)).1 ht.le,
    kernel_mono hz hr hs]

lemma min_nonpos (hz : 0 ≤ z) (hε : 0 < ε) (ho : z ∉ Icc ε (1/ε)) :
    minor ε z ≤ 0 := by
  have hl := lorentz_nonneg z
  unfold minor
  suffices z - ε * (1+z^2) ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hz this) (sq_nonneg _)) (by positivity)
  by_cases he : ε ≤ z
  · have h := (div_lt_iff₀ hε).mp (lt_of_not_ge fun h => ho ⟨he,h⟩)
    nlinarith [mul_le_mul_of_nonneg_left h.le hz]
  · nlinarith [mul_nonneg hε.le (sq_nonneg z)]

lemma min_back (hz : 0 ≤ z) (hε : 0 < ε) : 0 ≤ minor ε (-z) := by
  have := lorentz_nonneg (-z)
  exact mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hz)
    (sub_nonpos.mpr ((neg_nonpos.mpr hz).trans (by positivity)))) (sq_nonneg _)) (by positivity)

lemma min_abs (hε : 0 ≤ ε) (hε' : ε ≤ 1) (z : ℝ) :
    |minor ε z| ≤ 64 * (|z| * lorentz z) := by
  have hl := lorentz_nonneg z
  have he : |z - ε * (1+z^2)| ≤ 2*(1+z^2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ ε*(1+z^2) by positivity)]
    have ht : |z| ≤ 1+z^2 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (z+1),sq_nonneg (z-1)])
    linarith only [ht,mul_le_mul_of_nonneg_right hε' (show 0 ≤ 1+z^2 by positivity)]
  have hp : (1+z)^2 ≤ 2*(1+z^2) := by nlinarith [sq_nonneg (1-z)]
  unfold minor
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1+z)),
    abs_of_nonneg (show 0 ≤ lorentz z ^3 by positivity)]
  calc
    _ ≤ |z| * (2*(1+z^2)) * (2*(1+z^2)) * lorentz z ^ 3 := by gcongr
    _ = 4*((1+z^2)*lorentz z)^2*(|z| *lorentz z) := by ring
    _ ≤ 4*4^2*(|z| *lorentz z) := by gcongr; exact (lorentz_spec _).2
    _ = _ := by ring

lemma jet_norm (z : ℝ) : ‖jet z‖^2 = maj z ^ 2 := by
  simp only [jet,maj,lorentz,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma jet_maj (hz : 0 ≤ z) : ‖jet z‖^2 ≤ 4 * maj z := by
  rw [jet_norm,sq]
  exact mul_le_mul_of_nonneg_right (maj_le hz) (maj_pos hz)

lemma min_jet (hz : 0 ≤ z) (hε : 0 < ε) (hg : ∀ z ∈ Icc ε (1/ε), g z = 1) :
    minor ε z ≤ 8 * (‖g z‖^2 * ‖jet z‖^2) := by
  by_cases hs : z ∈ Icc ε (1/ε)
  · have hl := lorentz_nonneg z
    rw [hg _ hs,norm_one,one_pow,one_mul,jet_norm,minor,maj]
    calc
      _ ≤ z*z * (2*(1+z^2)) * lorentz z^3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hz)
          (by nlinarith [sq_nonneg (1-z)]) (sq_nonneg _) (by positivity)
      _ = 2*((1+z^2)*lorentz z)*(z*lorentz z)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(lorentz_spec z).2]) (sq_nonneg _)
  · exact (min_nonpos hz hε hs).trans (by positivity)

lemma min_win (hz : 0 ≤ z) (hε : 0 < ε) (hg : ∀ z ∈ Icc ε (1/ε), g z = 1) :
    minor ε z ≤ 128 * ‖g z‖^2 := by
  refine (min_jet hz hε hg).trans ?_
  have h := (jet_maj hz).trans (mul_le_mul_of_nonneg_left (maj_le hz) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖g z‖)]

end Holsm
