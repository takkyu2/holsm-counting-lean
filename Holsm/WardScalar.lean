module

public import Holsm.Lattice

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

def precision (K s : ℝ) := 4+3*s+K*s

/-- Scalar bookkeeping for the Ward identity. The filter error multiplies
only the positive current response, which the contact term controls. -/
lemma assemble {x a b c z y D L F K u ε s e : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hs : 0 < s) (hd : D ≤ K) (hk : 0 ≤ K)
    (hu : 0 < u) (he : 0 ≤ e) (he' : e ≤ u) (he₁ : e ≤ 1)
    (hε : precision K s * u ≤ s*ε)
    (hw : |s*(a-b)+c| ≤ x*u)
    (hb : |b-x*D| ≤ x*u)
    (hz : (1-e)*c ≤ z ∧ z ≤ c)
    (hm : |y-z| ≤ x*u)
    (hy : |y-x*L| ≤ x*u)
    (hf : |D-L/s-F| ≤ u) :
    |a-x*F| ≤ x*ε := by
  have h₁ := abs_le.mp hw
  have h₂ := abs_le.mp hb
  have h₃ := abs_le.mp hm
  have h₄ := abs_le.mp hy
  have h₅ : c ≤ x*u + s*(x*u) + x*(s*K) := by
    linarith only [h₁.2,mul_nonneg hs.le ha,mul_le_mul_of_nonneg_left h₂.2 hs.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hx) hs.le]
  have hc : e*c ≤ x*u+s*(x*u)+u*(x*(s*K)) := by
    have hp : 0 ≤ x*u+s*(x*u) := by positivity
    linarith only [mul_le_mul_of_nonneg_left h₅ he,mul_le_of_le_one_left hp he₁,
      mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ x*(s*K))]
  have hh : |x*s*D - x*L - x*s*F| ≤ x*s*u := by
    have hh := mul_le_mul_of_nonneg_left hf (mul_nonneg hx hs.le)
    rw [← abs_of_nonneg (mul_nonneg hx hs.le),← abs_mul,abs_of_nonneg (mul_nonneg hx hs.le)] at hh
    simpa only [mul_sub,show x*s*(L/s) = x*L by field_simp] using hh
  unfold precision at hε
  rw [← mul_le_mul_iff_right₀ hs,← abs_of_pos hs,← abs_mul,abs_of_pos hs,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,mul_le_mul_of_nonneg_left h₂.1 hs.le,
    mul_le_mul_of_nonneg_left h₂.2 hs.le,hz.1,hz.2,hc,h₃.1,h₃.2,h₄.1,h₄.2,
    (abs_le.mp hh).1,(abs_le.mp hh).2,mul_le_mul_of_nonneg_left hε hx,
    show 0 ≤ x*u by positivity,show 0 ≤ s*(x*u) by positivity,
    show 0 ≤ u*(x*(s*K)) by positivity]

lemma flat {P : Type} {S : Finset P} {g : P → ℝ} {y ε : ℝ}
    (h : ∀ p ∈ S, |g p-y| ≤ ε) :
    |∑ p ∈ S, g p - (S.card:ℝ)*y| ≤ S.card*ε := by
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (by rw [nsmul_eq_mul]))

end Ward

end Holsm
