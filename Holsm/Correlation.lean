module

public import Holsm.Fourier
public import Holsm.TimeBounds
public import Holsm.Response
public import Holsm.SourceCone
public import Holsm.Spatial

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma four_bracket (A B : G → Op E) (p : AddChar G ℂ) :
    bracket (star (four p A)) (four p B) =
      (vol G : ℂ)⁻¹ • ∑ i, ∑ j, p (i-j) • bracket (star (A i)) (B j) := by
  rw [four_star,four,four]
  have he (X Y : Op E) (a b : ℂ) : bracket (a • X) (b • Y) =
      (a*b) • bracket X Y := by
    rw [bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      smul_comm b a,← mul_smul,← mul_smul,smul_sub]
  rw [he,← mul_inv,← sq,← Complex.ofReal_pow,side_sq,bracket_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hh (X : Op E) (B : G → Op E) :
      bracket X (∑ i, B i) = ∑ i, bracket X (B i) := by
    simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  rw [hh]
  simp only [he,AddChar.neg_apply,neg_neg,sub_eq_add_neg,AddChar.map_add_eq_mul]

variable {H : Op E}

lemma signed_four (h : IsSelfAdjoint H) (F : ℝ → ℝ) (r : ℝ) (A : G → Op E)
    (p : AddChar G ℂ) :
    signed h F r (four p A) =
      (vol G:ℂ)⁻¹ • ∑ i, ∑ j, p (i-j) • localCorr h F r A i j := by
  unfold signed localCorr
  rw [← mult_apply, four_map, four_bracket, smul_comm (r:ℂ)]
  simp only [mult_apply,Finset.smul_sum,smul_comm (r:ℂ)]

lemma corr_eval (h : IsSelfAdjoint H) (F : ℝ → ℝ) (r : ℝ) (A : G → Op E)
    (p : AddChar G ℂ) (x : E) :
    ⟪x,signed h F r (four p A) x⟫_ℂ =
      (vol G:ℂ)⁻¹ * ∑ i, ∑ j, p (i-j) * ⟪x,localCorr h F r A i j x⟫_ℂ := by
  simp only [signed_four,smul_apply,inner_smul_right,sum_apply,inner_sum]

variable {s : Source} {J T C r : ℝ} {F : ℝ → ℝ}

def thermalCost (J T C r : ℝ) :=
  r * (C * (amplitude J * exp (velocity J * (T/r))))

lemma Realized.corr (h : Realized s J) (hf : timeBound (fun z => (F z:ℂ)) T C 0)
    (_ht : 0 < T) (_hc : 0 < C) (hr : 0 < r) (i j : s.G) :
    ‖localCorr h.pos.1 F r s.probe i j‖ ≤
      thermalCost J T C r * exp (-8 * sep s.d i j) := by
  have ha := amplitude_pos h.micro.grid.jpos
  have hv := velocity_pos h.micro.grid.jpos
  rw [localCorr,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,s.probe_star h,bracket_flip]
  unfold thermalCost
  rw [mul_assoc r,mul_assoc C,mul_assoc (amplitude J),← exp_add]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply timeBound.actionLocal hf h.pos.1 (s.probe j) r (commL (s.probe i)) (by positivity)
  intro t ht'
  change ‖bracket _ _‖ ≤ _
  rw [bracket_flip]
  refine (h.nn i j (t/r)).trans ?_
  rw [abs_div,abs_of_pos hr,sub_eq_add_neg,neg_mul]
  gcongr

end Holsm
