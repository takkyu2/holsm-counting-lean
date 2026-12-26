module

public import Holsm.PatchLight

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

namespace Ward

variable {s : Source} {A : s.G → Op s.E} {J T C r R : ℝ} {F : ℝ → ℝ}

def lightMass (J T C r : ℝ) := (r*(C*(2*(J^2)^2))) * totalLight J T r

lemma light_mass (m : LocalDynamics s J A) (hA : ∀ i, star (A i) = A i)
    (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) (R : ℝ) :
    |m.localValue F r R 0| ≤ lightMass J T C r := by
  let W := r*(C*(2*(J^2)^2))
  have hw : 0 ≤ W := by unfold W; positivity
  have hpair (i j : s.G) : ‖m.finiteCoeff F r R i j‖ ≤ W * light s J T r i j := by
    have hl := light_nonneg s J T r i j
    unfold LocalDynamics.finiteCoeff
    split
    · refine (m.expect _).trans ?_
      rw [localCorr,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,bracket_flip]
      refine (mul_le_mul_of_nonneg_left (hf.commutator (m.fragment j R) _ _ r
        (show 0 ≤ 2*(J^2)^2*light s J T r i j by positivity) ?_) hr.le).trans_eq ?_
      · intro t h
        rw [bracket_flip]; exact light_bound m hA i j R hr h
      · unfold W; ring
    · rw [norm_zero]
      positivity
  have hrow (j : s.G) :
      ‖∑ i, m.finiteCoeff F r R i j‖ ≤ lightMass J T C r := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => hpair i j).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (light_sum m ht hr j) hw
  rw [LocalDynamics.localValue,actual,waves]
  simp only [wave,pairing,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_add,Complex.ofReal_zero,
    Complex.exp_zero,one_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (vol_pos _).le,
    inv_mul_le_iff₀ (vol_pos _),Finset.sum_comm]
  exact (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hrow j).trans_eq
    (by rw [nsmul_eq_mul,Finset.card_univ,vol]))

lemma local_sub (m : LocalDynamics s J A) (F₁ F₂ : ℝ → ℝ) (r R : ℝ) :
    m.localValue (fun z => F₁ z - F₂ z) r R 0 =
      m.localValue F₁ r R 0 - m.localValue F₂ r R 0 := by
  have hc (i j) : m.finiteCoeff (fun z => F₁ z-F₂ z) r R i j =
      m.finiteCoeff F₁ r R i j - m.finiteCoeff F₂ r R i j := by
    unfold LocalDynamics.finiteCoeff
    split
    · have h (X Y Z : Op s.E) : bracket X (Y-Z) = bracket X Y - bracket X Z := by
        unfold bracket; noncomm_ring
      simp only [localCorr,mult,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,
        h,smul_sub,sub_apply,inner_sub_right]
    simp
  simp only [LocalDynamics.localValue,actual,waves,hc,mul_sub,Finset.sum_sub_distrib,Complex.sub_re]

end Ward

end Holsm
