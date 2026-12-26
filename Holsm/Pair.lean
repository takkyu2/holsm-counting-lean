module

public import Holsm.Fast
public import Holsm.Correlation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}
variable {C T M : ℝ}

lemma multi_pair (h : IsSelfAdjoint H) (r : ℝ) (hf : fastTime f C) (hg : fastTime g C)
    (ht : 0 ≤ T) (hm : 0 ≤ M)
    (hx : ∀ t : ℝ, |t| ≤ T → ∀ u : ℝ, |u| ≤ T →
      ‖bracket (evolve (Complex.I • H) A (t/r))
        (evolve (Complex.I • H) B (u/r))‖ ≤ M) :
    ‖bracket (mult h f r A) (mult h g r B)‖ ≤
      C^2*M + (C^2/(1+T)^16)*(6*‖A‖*‖B‖) := by
  have hc := hf.1
  have hl (t : ℝ) (ht' : |t| ≤ T) :
      ‖bracket (evolve (Complex.I • H) A (t/r)) (mult h g r B)‖ ≤
        C*M + C/(1+T)^16*(2*‖B‖*‖A‖) := by
    rw [bracket_flip]
    refine (timeBound.commutator (hg.2 T ht) h _ _ r hm (fun u hu => ?_)).trans_eq ?_
    · rw [bracket_flip]; exact hx _ ht' u hu
    rw [evolve_isometry (iskew h.star_eq)]
  have he := timeBound.commutator (hf.2 T ht) h A (mult h g r B) r
    (by positivity) hl
  refine he.trans ?_
  have hb := hg.bound h B r
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))).trans_eq (by ring)

lemma fast_tail (hr : 0 < r) (hy : r ≤ 1) {d : ℝ} (hd : 0 ≤ d) :
    1/(1+r*d)^16 ≤ (1/r)^8 * tail 1 d ^ 2 := by
  have h₁ : r*(1+d) ≤ 1+r*d := by linarith
  have h₂ : r*(1+d) ≤ (1+r*d)^2 := h₁.trans (le_self_pow₀
    (le_add_of_nonneg_right (mul_nonneg hr.le hd)) (by decide))
  rw [tail,one_mul,div_pow,div_pow,one_pow,one_pow,one_div,one_div,one_div,
    ← mul_inv,inv_le_inv₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ (by positivity) h₂ 8
  rw [mul_pow,← pow_mul] at he
  convert he using 1
  ring

lemma rapid_exp {d : ℝ} (hd : 0 ≤ d) : Real.exp (-4*d) ≤ 256 * tail 1 d ^ 2 := by
  have h1 := tail_exp (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
  have h2 : tail 1 (d/2) ≤ 16*tail 1 d := by
    unfold tail
    rw [one_mul,one_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    have he := pow_le_pow_left₀ (by positivity) (show 1+d ≤ 2*(1+d/2) by linarith) 4
    rw [mul_pow] at he
    linarith
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le (h1.trans h2) 2
  rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-4*(d/2)) = -4*d by norm_num;ring,mul_pow] at hu
  exact hu.trans_eq (by norm_num)

end Holsm
