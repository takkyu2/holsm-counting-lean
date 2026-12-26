module

public import Holsm.JetBand

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Q P B A : Op E} {r C T ε t : ℝ}

lemma jet_skew (h : IsSelfAdjoint H) (hq : IsSelfAdjoint Q) (r : ℝ) :
    star (mult h jet r Q) = -mult h jet r Q := by
  rw [mult_star,hq.star_eq]
  unfold mult
  simp [jet,eta_conj,neg_smul]

lemma resolventExists {X : Op E} (hx : star X = -X) :
    ∃ R : Op E, ‖R‖ ≤ 1 ∧ (1-X)*R = 1 ∧ R*(1-X) = 1 := by
  have hh : IsSelfAdjoint (Complex.I • X) := by
    change star _ = _
    simp only [star_smul,hx,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,neg_neg]
  let f := fun z : ℝ => 1 + Complex.I * (z:ℂ)
  have he : diag hh f = 1-X := by
    rw [show f = fun z : ℝ => (1:ℂ) + Complex.I * (z:ℂ) by rfl,diag_add,diag_const,one_smul]
    have ht : diag hh (fun z => Complex.I * (z:ℂ)) =
        Complex.I • diag hh (fun z => (z:ℂ)) := by simp [diag,Finset.smul_sum,mul_smul]
    rw [ht,diag_self,← mul_smul,Complex.I_mul_I,neg_one_smul,sub_eq_add_neg]
  have hn (z) : 1 ≤ ‖f z‖ := by
    have hb := Complex.re_le_norm (f z)
    simpa only [f,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero] using hb
  have hf (z) : f z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hn z))
  refine ⟨diag hh (fun z => (f z)⁻¹),?_,?_,?_⟩
  · exact diag_bound hh zero_le_one fun i => by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (hn _)
  · rw [← he,diag_mul]
    simp only [mul_inv_cancel₀ (hf _),diag_const,one_smul]
  · rw [← he,diag_mul]
    simp only [inv_mul_cancel₀ (hf _),diag_const,one_smul]

/-- Saturation by the resolvent on the imaginary axis. -/
structure Capped (X A : Op E) : Prop where
  bound : ‖1 + A‖ ≤ 1
  left : (1-X)*(1+A) = 1
  right : (1+A)*(1-X) = 1

lemma cap_exists {X : Op E} (h : star X = -X) : ∃ A, Capped X A := by
  obtain ⟨R,hr,hl,hq⟩ := resolventExists h
  exact ⟨R-1,by constructor <;> rwa [add_sub_cancel]⟩

namespace Capped
variable {X Y : Op E}

omit [FiniteDimensional ℂ E] in
lemma front (h : Capped X A) : A = X * (1+A) := by
  have hh := h.left
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at hh
  exact add_left_cancel hh

omit [FiniteDimensional ℂ E] in
lemma back (h : Capped X A) : A = (1+A)*X := by
  have hh := h.right
  rw [mul_sub,mul_one,sub_eq_iff_eq_add] at hh
  exact add_left_cancel hh

omit [FiniteDimensional ℂ E] in
lemma small (h : Capped X A) (x : E) : ‖A x‖ ≤ ‖X x‖ := by
  rw [h.back,eval_mul]
  exact act_contract h.bound _

omit [FiniteDimensional ℂ E] in
lemma norm (h : Capped X A) : ‖A‖ ≤ 2 := by
  refine A.opNorm_le_bound zero_le_two fun x => ?_
  have hb := act_contract h.bound x
  change ‖x + A x‖ ≤ ‖x‖ at hb
  linarith [show ‖A x‖ - ‖x+A x‖ ≤ ‖x‖ by
    simpa using norm_sub_norm_le (A x) (x+A x)]

lemma compare (h : Capped X A) (g : Capped Y B) (Z : Op E) :
    ‖A*Z-Z*B‖ ≤ ‖X*Z-Z*Y‖ := by
  have he : A*Z-Z*B = (1+A)*(X*Z-Z*Y)*(1+B) := by
    rw [mul_sub,sub_mul,← mul_assoc (1+A) X,← h.back,← mul_assoc (1+A) Z Y,
      mul_assoc _ Y,← g.front]
    noncomm_ring
  rw [he]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) g.bound).trans
    ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) h.bound)))

lemma diff (h : Capped X A) (g : Capped Y B) : ‖A-B‖ ≤ ‖X-Y‖ := by
  simpa using h.compare g 1

lemma comm (h : Capped X A) (Z : Op E) : ‖bracket A Z‖ ≤ ‖bracket X Z‖ := h.compare h Z

lemma evolve_cap (h : Capped X A) (hh : IsSelfAdjoint H) (t : ℝ) :
    Capped (evolve (Complex.I • H) X t) (evolve (Complex.I • H) A t) := by
  have ho : evolve (Complex.I • H) 1 t = 1 := by
    rw [evo_rot hh.star_eq,mul_one,Unitary.mul_star_self_of_mem (rot_mem hh.star_eq t)]
  have ha : evolve (Complex.I • H) (1+A) t = 1 + evolve (Complex.I • H) A t := by
    rw [show 1+A = 1- -A by abel,evo_sub,ho]
    simp [evolve]
  have hx : evolve (Complex.I • H) (1-X) t = 1 - evolve (Complex.I • H) X t := by
    rw [evo_sub,ho]
  constructor
  · rw [← ha,evolve_isometry (iskew hh.star_eq)]
    exact h.bound
  · rw [← hx,← ha,← evo_mul hh.star_eq,h.left,ho]
  · rw [← hx,← ha,← evo_mul hh.star_eq,h.right,ho]

end Capped

end Holsm
