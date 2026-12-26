module

public import Holsm.LocalFilter
public import Holsm.Neumann

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

namespace LocalDynamics

variable {s : Source} {J R D r T C : ℝ} {A : s.G → Op s.E}
variable {F : ℝ → ℝ}

lemma far_zero (m : LocalDynamics s J A) (hR : 0 ≤ R) (i j : s.G) (h : J+R < sep s.d i j) (r : ℝ)
    (F : ℝ → ℝ) : localCorr (m.fragment j R) F r A i j = 0 := by
  classical
  have hu : Commute (star (A i)) (fragmentH s j R) := by
    apply Commute.sum_right
    intro k _
    unfold confined
    split
    · next hk =>
        have hf : J < sep s.d k i := by
          rw [m.grid.sep_symm]
          have ht := patch_iff.mp hk
          linarith [m.grid.tri i k j,m.grid.sep_symm k j]
        have he := congrArg star (m.off k i hf).eq
        rw [star_mul,star_mul,m.herm] at he
        exact he
    · exact Commute.zero_right _
  rw [localCorr,bracket,(mult_comm (m.fragment j R) hu (m.commute i j (by linarith)) _ _).eq,sub_self,smul_zero]

def corrScale (J T C r : ℝ) :=
  coefScale J T C r + r*(2*J^2*(C*J^2))*exp (16*J)

lemma corrScale_pos (hj : 0 < J) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r) :
    0 < corrScale J T C r := by
  have := coefScale_pos hj ht hc hr
  unfold corrScale
  positivity

lemma corr_decay (m : LocalDynamics s J A)
    (ht : 0 < T) (hc : 0 < C) (hr : 0 < r) (hf : timeBound (fun z => (F z:ℂ)) T C 0)
    (i j : s.G) :
    ‖localCorr m.pos.1 F r A i j‖ ≤ corrScale J T C r * exp (-8*sep s.d i j) := by
  let d := sep s.d i j
  have hj := m.grid.jpos
  have hd : 0 ≤ d := sep_nn ..
  by_cases h : d ≤ 2*J
  · have hA : ‖star (A i)‖ ≤ J^2 := (norm_star _).le.trans (m.norm i)
    have hB : ‖mult m.pos.1 (fun z => (F z:ℂ)) r (A j)‖ ≤ C*J^2 := by
      exact hf.actionLocal m.pos.1 (A j) r LinearMap.id (sq_nonneg _)
        (fun t _ => (evolve_isometry (iskew m.pos.1.star_eq) _ _).le.trans (m.norm j))
    rw [localCorr,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have hs := coefScale_pos hj ht hc hr
    refine (mul_le_mul_of_nonneg_left ((bracket_norm ..).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hA zero_le_two) hB (norm_nonneg _) (by positivity))) hr.le).trans ?_
    rw [corrScale,add_mul,mul_assoc (r*(2*J^2*(C*J^2))),← exp_add]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by change 0 ≤ 16*J + -8*d; linarith))
  let L := d/(2*J^2)
  have hl : L ≤ d/2 := by
    have hh := m.pad
    exact div_le_div_of_nonneg_left hd (by norm_num) (by linarith [m.grid.one])
  have hw : L ≤ s.width J := by
    have hu : d ≤ ‖s.d‖ := norm_le_pi_norm s.d (i-j)
    have h1 : L ≤ d/J/J := by unfold L; field_simp; linarith
    exact h1.trans (div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hu hj.le).trans (le_max_right ..)) hj.le)
  have hz := m.corr_change i j hd (R:=L) (by unfold L; field_simp; exact le_rfl) hw ht hc hr hf
  rw [m.far_zero (show 0 ≤ L by unfold L; positivity) i j (by change J+L < d; linarith),sub_zero] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (exp_pos _).le)

end LocalDynamics

end Holsm
