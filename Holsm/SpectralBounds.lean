module

public import Holsm.Response
public import Holsm.Middle

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}

variable {ε M : ℝ}

lemma spect_neg (h : IsSelfAdjoint H) (x : E) (u : ℝ → ℝ) :
    spect h x (fun t => -u t) = -spect h x u := by
  simp only [spect,neg_mul,Finset.sum_neg_distrib]

lemma spect_sub (h : IsSelfAdjoint H) (x : E) (u v : ℝ → ℝ) :
    spect h x (fun t => u t - v t) = spect h x u - spect h x v := by
  simp only [spect,sub_mul,Finset.sum_sub_distrib]

lemma spect_div (h : IsSelfAdjoint H) (x : E) (u : ℝ → ℝ) (b : ℝ) :
    spect h x (fun t => u t / b) = spect h x u / b := by
  simp only [spect,div_mul_eq_mul_div,Finset.sum_div]

lemma sample_maj (h : IsSelfAdjoint H) (r : ℝ) (A : Op E) (x : E) :
    sample h maj r A x =
    spect h (A x) (fun t => r*maj (t/r)) + spect h (star A x) (fun t => r*maj (t/r)) := by
  simp only [sample,maj_odd,spect_neg,sub_neg_eq_add,spect_mul,mul_add]

lemma sample_even (h : IsSelfAdjoint H) (r : ℝ) (A : Op E) (x : E) :
    sample h maj r (star A) x = sample h maj r A x := by
  rw [sample_maj,sample_maj,star_star,add_comm]

lemma sample_nonneg (h : PositiveH H) (hr : 0 < r) (A : Op E) (x : E) :
    0 ≤ sample h.1 maj r A x := by
  have hh (u : E) : 0 ≤ spect h.1 u (fun t => r*maj (t/r)) := by
    conv_lhs => rw [← spect_zero h.1 u]
    exact spect_le h u fun t ht => mul_nonneg hr.le (maj_pos (div_nonneg ht hr.le))
  rw [sample_maj]; exact add_nonneg (hh _) (hh _)

lemma sample_mono (h : PositiveH H) (hr : 0 < r) {s : ℝ} (hs : r ≤ s) (A : Op E) (x : E) :
    sample h.1 maj r A x ≤ 16 * sample h.1 maj s A x := by
  rw [sample_maj,sample_maj,mul_add,← spect_mul,← spect_mul]
  exact add_le_add (spect_le h _ fun _ ht => maj_mono ht hr hs)
    (spect_le h _ fun _ ht => maj_mono ht hr hs)

lemma sample_abs (h : PositiveH H) (hr : 0 < r) (hε : 0 < ε) (hε' : ε ≤ 1)
    (A : Op E) (x : E) :
    |sample h.1 (minor ε) r A x| ≤ 64*sample h.1 maj r A x := by
  have hb (u : E) (f : ℝ → ℝ) (hf : ∀ t ≥ 0, |f t| ≤ 64*maj (t/r)) :
      |spect h.1 u f| ≤ 64*spect h.1 u (fun t => maj (t/r)) := by
    rw [← spect_mul,abs_le,← spect_neg]
    exact ⟨spect_le h u fun t ht => (abs_le.mp (hf t ht)).1,
      spect_le h u fun t ht => (abs_le.mp (hf t ht)).2⟩
  rw [sample_maj,spect_mul,spect_mul,← mul_add,mul_left_comm,sample,abs_mul,abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans ?_) hr.le
  rw [mul_add]
  apply add_le_add
  · exact hb _ _ fun t ht => by
      simpa only [maj,abs_of_nonneg (div_nonneg ht hr.le)] using min_abs hε.le hε' (t/r)
  · exact hb _ _ fun t ht => by
      simpa only [maj,lorentz_even,abs_neg,abs_of_nonneg (div_nonneg ht hr.le)] using min_abs hε.le hε' (-(t/r))

lemma sample_diff (h : PositiveH H) (hr : 0 < r) (hm : 1 ≤ M) (hε : ε = 1/(1024*M^2))
    (A : Op E) (x : E) :
    floorCoeff M * (sample h.1 maj r A x - 64 *
      (sample h.1 maj (r/M) A x + sample h.1 maj (M*r) A x / M^2)) ≤
      sample h.1 (minor ε) r A x + sample h.1 (minor ε) r (star A) x := by
  have hm' : 0 < M := by linarith
  have he (t : ℝ) (ht : 0 ≤ t) :
      floorCoeff M * (r*maj (t/r) - 64 *
        ((r/M)*maj (t/(r/M)) + (M*r)*maj (t/(M*r))/M^2)) ≤
      r * (minor ε (t/r) - minor ε (-(t/r))) := by
    rw [show t/(r/M) = M*(t/r) by field_simp,show t/(M*r) = (t/r)/M by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_diff hm (div_nonneg ht hr.le) hε) hr.le)
    exact le_of_eq (by field_simp)
  have he' (u : E) := spect_le h u he
  simp only [spect_mul,spect_sub,spect_add,spect_div] at he'
  rw [sample_maj,sample_maj,sample_maj,sample,sample,star_star]
  simp only [spect_mul]
  linear_combination he' (A x) + he' (star A x)

lemma sample_forward (h : PositiveH H) (hr : 0 < r) (hε : 0 < ε)
    (hg : ∀ z ∈ Icc ε (1/ε), g z = 1) (ha : 0 < a)
    (hs : ∀ z, z ∉ Icc a b → g z = 0) (A : Op E) (x : E) :
    sample h.1 (minor ε) r A x ≤ 128 * sample h.1 (fun z => ‖g z‖^2) r A x := by
  rw [sample,sample,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [mul_sub,← spect_mul,← spect_mul]
  refine sub_le_sub (spect_le h _ fun t ht => min_win (div_nonneg ht hr.le) hε hg)
    (spect_le h _ ?_)
  intro t ht
  have hp := div_nonneg ht hr.le
  rw [hs _ (fun he => by linarith [he.1]),norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact min_back hp hε

lemma sample_jet (h : PositiveH H) (hr : 0 < r) (hε : 0 < ε)
    (hg : ∀ z ∈ Icc ε (1/ε), g z = 1)
    (A : Op E) (x : E) :
    sample h.1 (minor ε) r A x ≤
      r * (8 * ‖diag h.1 (fun z => g (z/r)) (diag h.1 (fun z => jet (z/r)) (A x))‖^2) := by
  rw [sample,← eval_mul,diag_mul,diag_norm,← spect_mul]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have hh : 0 ≤ spect h.1 (star A x) (fun t => minor ε (-(t/r))) := by
    conv_lhs => rw [← spect_zero h.1 (star A x)]
    exact spect_le h _ fun t ht => min_back (div_nonneg ht hr.le) hε
  refine (sub_le_self _ hh).trans (spect_le h _ fun t ht => ?_)
  rw [norm_mul,mul_pow]
  exact min_jet (div_nonneg ht hr.le) hε hg

lemma sample_jet_upper (h : PositiveH H) (hr : 0 < r) (A : Op E) (x : E) :
    r * ‖diag h.1 (fun z => jet (z/r)) (A x)‖^2 ≤ 4*sample h.1 maj r A x := by
  have hh : 0 ≤ spect h.1 (star A x) (fun t => r*maj (t/r)) := by
    conv_lhs => rw [← spect_zero h.1 (star A x)]
    exact spect_le h _ fun t ht => mul_nonneg hr.le (maj_pos (div_nonneg ht hr.le))
  rw [sample_maj,diag_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (by norm_num))
  rw [← spect_mul,← spect_mul]
  exact spect_le h _ fun t ht => (mul_le_mul_of_nonneg_left
    (jet_maj (div_nonneg ht hr.le)) hr.le).trans_eq (by ring)

/-- Symmetrized longitudinal density response, per normalized Fourier mode.
Divide by |q|² after the large volume limit. -/
def response (h : IsSelfAdjoint H) (r : ℝ) (A : Op E) (x : E) :=
  spect h (A x) (fun t => t/(1+(t/r)^2)) + spect h (star A x) (fun t => t/(1+(t/r)^2))

lemma response_sandwich (h : PositiveH H) (hr : 0 < r) (A : Op E) (x : E) :
    response h.1 r A x ≤ 4*sample h.1 maj r A x ∧
    sample h.1 maj r A x ≤ 4*response h.1 r A x := by
  have hh (t : ℝ) (ht : 0 ≤ t) :
      t/(1+(t/r)^2) ≤ 4*(r*maj (t/r)) ∧ r*maj (t/r) ≤ 4*(t/(1+(t/r)^2)) := by
    have he : t/(1+(t/r)^2) = r*kernel (t/r) := by unfold kernel; field_simp
    rw [he]
    obtain ⟨hl,hu⟩ := compare_kernel (div_nonneg ht hr.le)
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hr.le,mul_le_mul_of_nonneg_left hu hr.le]
  rw [response,sample_maj,mul_add,mul_add]
  simp only [← spect_mul]
  exact ⟨add_le_add (spect_le h _ fun t ht => (hh t ht).1) (spect_le h _ fun t ht => (hh t ht).1),
    add_le_add (spect_le h _ fun t ht => (hh t ht).2) (spect_le h _ fun t ht => (hh t ht).2)⟩

end Holsm
