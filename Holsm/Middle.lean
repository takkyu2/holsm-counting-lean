module

public import Holsm.Pointwise

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {z r ε M : ℝ}

lemma small_tail (hm : 1 ≤ M) (hz : 0 ≤ z) (hs : M*z ≤ 1) :
    maj z ≤ 32 * (maj (M*z) / M) := by
  have hm' : 0 < M := by linarith
  have hu : lorentz z ≤ 4 :=
    (le_mul_of_one_le_left (lorentz_nonneg _) (by nlinarith : 1 ≤ 1+z^2)).trans
      (lorentz_spec z).2
  have hl := (lorentz_spec (M*z)).1.trans (mul_le_mul_of_nonneg_right
    (show 1+(M*z)^2 ≤ 2 by nlinarith [mul_nonneg hm'.le hz]) (lorentz_nonneg _))
  rw [maj,maj,mul_assoc M z,mul_div_cancel_left₀ _ hm'.ne']
  exact (mul_le_mul_of_nonneg_left (by linarith : lorentz z ≤ 32*lorentz (M*z)) hz).trans_eq (by ring)

lemma large_tail (hm : 1 ≤ M) (hs : M ≤ z) :
    maj z ≤ 32 * (maj (z/M) / M) := by
  have hm' : 0 < M := by linarith
  have hz := hm'.trans_le hs
  have hu (x : ℝ) : x * maj x ≤ 4 := by
    unfold maj
    nlinarith [lorentz_nonneg x,(lorentz_spec x).2]
  have hl : (1:ℝ)/8 ≤ (z/M)*maj (z/M) := by
    have h1 : 1 ≤ z/M := (le_div_iff₀ hm').mpr (by linarith)
    have he : 1+(z/M)^2 ≤ 2*(z/M)^2 := by nlinarith
    unfold maj
    linarith only [(lorentz_spec (z/M)).1,mul_le_mul_of_nonneg_right he (lorentz_nonneg (z/M))]
  apply le_of_mul_le_mul_left _ hz
  rw [show z*(32*(maj (z/M)/M)) = 32*((z/M)*maj (z/M)) by ring]
  linarith [hu z]

lemma middle_mass (hm : 1 ≤ M) (hz : 0 ≤ z) (hs : 1 ≤ M*z) (hb : z ≤ M) :
    1/(8*M) ≤ maj z := by
  have hm' : 0 < M := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hh : 1+z^2 ≤ 2*M*z := by nlinarith
  unfold maj
  linarith only [(lorentz_spec z).1,mul_le_mul_of_nonneg_right hh (lorentz_nonneg z)]

lemma odd_formula (ε z : ℝ) :
    minor ε z - minor ε (-z) =
      2*maj z * (2*maj z ^2 - ε*((1+z^2)*lorentz z)^2) := by
  simp only [minor,maj,lorentz_even]
  ring

lemma min_diff (hm : 1 ≤ M) (hz : 0 ≤ z) (hε : ε = 1/(1024*M^2)) :
    floorCoeff M * (maj z - 64*(maj (M*z)/M + maj (z/M)/M)) ≤
      minor ε z - minor ε (-z) := by
  have hm' : 0 < M := by linarith
  have hc : 0 < floorCoeff M := by unfold floorCoeff; positivity
  have hl := maj_pos hz
  have hs := div_nonneg (maj_pos (mul_nonneg hm'.le hz)) hm'.le
  have hb := div_nonneg (maj_pos (div_nonneg hz hm'.le)) hm'.le
  have ht : ε*((1+z^2)*lorentz z)^2 ≤ floorCoeff M/2 := by
    rw [hε]
    have h := lorentz_nonneg z
    calc
      _ ≤ 1/(1024*M^2)*4^2 := by gcongr; exact (lorentz_spec _).2
      _ = _ := by unfold floorCoeff; ring
  rw [odd_formula]
  have hmin : -(floorCoeff M * maj z) ≤
      2*maj z * (2*maj z ^2 - ε*((1+z^2)*lorentz z)^2) := by
    linarith only [mul_le_mul_of_nonneg_left ht hl,mul_nonneg hl (sq_nonneg (maj z))]
  rcases le_total (M*z) 1 with he | he
  · refine le_trans ?_ hmin
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [small_tail hm hz he]) hc.le
  rcases le_total M z with he' | he'
  · refine le_trans ?_ hmin
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [large_tail hm he']) hc.le
  have hmid : floorCoeff M ≤ 2*maj z ^2 := by
    calc
      _ = 2*(1/(8*M))^2 := by unfold floorCoeff; ring
      _ ≤ _ := by gcongr; exact middle_mass hm hz he he'
  calc
    _ ≤ floorCoeff M * maj z := mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left ht hl,mul_le_mul_of_nonneg_left hmid hl]

end Holsm
