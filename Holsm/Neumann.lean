module

public import Holsm.Observation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H A B : Op E} {r : ℝ} {x : E}

/-- Compact real-time approximants of the *actual* imaginary-frequency
kernel. Their relative error, including at arbitrarily large energy, is
at most (15/16)^n. -/
def residual (z : ℝ) := 1-(1+z^2)*lorentz z/4
def approxKernel (n : ℕ) (z : ℝ) := kernel z * (1-residual z^n)

lemma residual_bounds (z : ℝ) : residual z ∈ Icc 0 (15/16:ℝ) := by
  obtain ⟨hl,hu⟩ := eta_norm z
  unfold residual lorentz
  constructor <;> linarith

lemma approx_odd (n : ℕ) (z : ℝ) : approxKernel n (-z) = -approxKernel n z := by
  simp [approxKernel,residual,lorentz_even,kernel,neg_div,neg_mul]

lemma approx_step (n : ℕ) (z : ℝ) :
    approxKernel (n+1) z = maj z/4 + residual z*approxKernel n z := by
  have he : kernel z * (1-residual z) = maj z/4 := by
    unfold residual kernel maj
    have hz : 0 < 1+z^2 := by positivity
    field_simp
    ring
  rw [approxKernel,approxKernel,pow_succ,← he]
  ring

lemma residual_time : finiteTime (fun z => (residual z:ℂ)) := by
  have h₂ : finiteTime (fun z => (z:ℂ)^2 * (lorentz z:ℂ)) := by
    convert (x_eta_finite.mul x_eta_finite.flip).scale (-1) using 1
    funext x
    rw [lorentz_cast,Complex.ofReal_neg]
    ring
  convert (finiteTime.const 1).sub ((lorentz_time.add h₂).scale (1/4)) using 1
  funext z
  unfold residual
  push_cast
  ring

lemma approx_time (n : ℕ) : finiteTime (fun z => (approxKernel n z:ℂ)) := by
  induction n with
  | zero => simpa [approxKernel] using finiteTime.const 0
  | succ n ih =>
    convert (major_time.scale (1/4)).add (residual_time.mul ih) using 1
    funext z
    rw [approx_step]
    unfold major maj
    push_cast
    ring

lemma approx_response (h : PositiveH H) (hr : 0 < r) (n : ℕ) (A : Op E) (x : E) :
    (1-(15/16:ℝ)^n) * response h.1 r A x ≤ sample h.1 (approxKernel n) r A x ∧
    sample h.1 (approxKernel n) r A x ≤ response h.1 r A x := by
  have hh (z : ℝ) (hz : 0 ≤ z) : (1-(15/16:ℝ)^n) * (z/(1+(z/r)^2)) ≤
      r*approxKernel n (z/r) ∧ r*approxKernel n (z/r) ≤ z/(1+(z/r)^2) := by
    have he : r*kernel (z/r) = z/(1+(z/r)^2) := by rw [kernel,← mul_div_assoc,mul_div_cancel₀ _ hr.ne']
    have ht := residual_bounds (z/r)
    rw [approxKernel,← mul_assoc,he,mul_comm (1-_)]
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ ht.1 ht.2 n) _) (by positivity),
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (pow_nonneg ht.1 _))⟩
  rw [response,sample]
  simp only [approx_odd,spect_neg,sub_neg_eq_add,mul_add,← spect_mul]
  exact ⟨add_le_add (spect_le h _ (fun z hz => (hh z hz).1))
    (spect_le h _ (fun z hz => (hh z hz).1)),
    add_le_add (spect_le h _ (fun z hz => (hh z hz).2))
      (spect_le h _ (fun z hz => (hh z hz).2))⟩

lemma approx_rel (n : ℕ) (hn : 32 ≤ n) : (1:ℝ)/2 ≤ 1-(15/16:ℝ)^n := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num) hn
  norm_num at h
  linarith

end Holsm
