module

public import Holsm.Short

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

namespace LocalDynamics

variable {s : Source} {J R D r T C : ℝ} {A : s.G → Op s.E}
variable {F : ℝ → ℝ}

def exactCoeff (m : LocalDynamics s J A) (F : ℝ → ℝ) (r : ℝ) (i j : s.G) :=
  ⟪s.Ω,localCorr m.pos.1 F r A i j s.Ω⟫_ℂ

def finiteCoeff (m : LocalDynamics s J A) (F : ℝ → ℝ) (r R : ℝ) (i j : s.G) :=
  if sep s.d i j ≤ R then ⟪s.Ω,localCorr (m.fragment j R) F r A i j s.Ω⟫_ℂ else 0

def localValue (m : LocalDynamics s J A) (F : ℝ → ℝ) (r R : ℝ) (q : Plane) :=
  actual s.d (m.finiteCoeff F r R) q

lemma expect (m : LocalDynamics s J A) (X : Op s.E) : ‖⟪s.Ω,X s.Ω⟫_ℂ‖ ≤ ‖X‖ := by
  refine (norm_inner_le_norm ..).trans ?_
  rw [m.unit,one_mul]
  exact (X.le_opNorm _).trans_eq (by rw [m.unit,mul_one])

lemma coeff_decay (m : LocalDynamics s J A) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) (i j : s.G) :
    ‖m.exactCoeff F r i j‖ ≤ corrScale J T C r * exp (-8*sep s.d i j) :=
  (m.expect _).trans (m.corr_decay ht hc hr hf _ _)

lemma coeff_error (m : LocalDynamics s J A) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0)
    (hR : R ∈ Icc 0 (s.width J)) (i j : s.G) :
    ‖m.exactCoeff F r i j - m.finiteCoeff F r R i j‖ ≤
      corrScale J T C r * exp (-4*R) * exp (-4*sep s.d i j) := by
  have hj := m.grid.jpos
  have ha := corrScale_pos hj ht hc hr
  unfold finiteCoeff
  rw [mul_assoc,← exp_add]
  split
  · next h =>
      have h₂ : R ≤ 2*J^2*R := le_mul_of_one_le_left hR.1 (by linarith [m.pad,m.grid.one])
      rw [exactCoeff,← inner_sub_right,← sub_apply]
      exact (m.expect _).trans ((m.corr_change i j hR.1 h₂ hR.2 ht hc hr hf).trans
        (mul_le_mul (le_add_of_nonneg_right (by positivity))
          (exp_le_exp.mpr (by linarith)) (exp_pos _).le ha.le))
  · next h =>
      rw [sub_zero]
      exact (m.coeff_decay ht hc hr hf i j).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) ha.le)

def totalScale (J T C r : ℝ) := corrScale J T C r * (98*J)

lemma value_error (m : LocalDynamics s J A) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0)
    (hR : R ∈ Icc 0 (s.width J)) (q : Plane) :
    |actual s.d (m.exactCoeff F r) q - m.localValue F r R q| ≤
      totalScale J T C r * exp (-4*R) := by
  have hj := m.grid.jpos
  have ha := corrScale_pos hj ht hc hr
  rw [localValue,actual,actual,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [waves,← mul_sub,← Finset.sum_sub_distrib]
  refine (grid_mean m.grid (B:=corrScale J T C r * exp (-4*R)) (by positivity) ?_).trans_eq
    (by unfold totalScale; ring)
  intro i j
  rw [norm_mul,show wave q 0 (s.d (i-j)) 0 = phase (pairing q (s.d (i-j))) 1 by simp [wave,phase],
    phase_norm,one_mul]
  exact m.coeff_error ht hc hr hf hR i j

lemma bin_error (m : LocalDynamics s J A) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0)
    (hR : R ∈ Icc 0 (s.width J)) {q : Plane} {δ : ℝ} (hd : δ ≤ 1)
    {p : AddChar s.G ℂ} (hp : p ∈ mesh s.d q δ) :
    |energy (signed m.pos.1 F r (four p A)) s.Ω - m.localValue F r R q| ≤
      2*totalScale J T C r * δ + totalScale J T C r * exp (-4*R) := by
  obtain ⟨u,hu,hl⟩ := mesh_iff.mp hp
  have h : energy (signed m.pos.1 F r (four p A)) s.Ω = actual s.d (m.exactCoeff F r) u := by
    rw [energy,corr_eval,actual,waves]
    unfold matchesAt at hu
    simp only [hu,phase,exactCoeff,wave,mul_one,zero_mul,add_zero]
  have hj := m.grid.jpos
  have ha := corrScale_pos hj ht hc hr
  rw [h]
  refine (abs_sub_le _ (actual s.d (m.exactCoeff F r) q) _).trans
    (add_le_add ?_ (m.value_error ht hc hr hf hR q))
  exact (actual_lip m.grid ha.le (m.coeff_decay ht hc hr hf) (hl.trans hd)).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))

end LocalDynamics

end Holsm
