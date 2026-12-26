module

public import Holsm.Fragment

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

namespace LocalDynamics

variable {s : Source} {J R D r T C : ℝ} {A : s.G → Op s.E}
variable {F : ℝ → ℝ}

lemma fragment (m : LocalDynamics s J A) (i : s.G) (R : ℝ) :
    IsSelfAdjoint (fragmentH s i R) := (m.shrink i R).bulk_star

def boxScale (J T C r : ℝ) :=
  C*(coneConst J (T/r)*(98*J)*(T/r))

lemma boxScale_pos (hj : 0 < J) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r) :
    0 < boxScale J T C r := by unfold boxScale coneConst; positivity

lemma cone_inc (hj : 0 < J) {t u : ℝ} (h : |u| ≤ |t|) : coneConst J u ≤ coneConst J t := by
  have hh := rate_pos (by positivity : 0 < J^2) (32*J^2)
  unfold coneConst
  gcongr

lemma close (m : LocalDynamics s J A) (i : s.G)
    (hd : 0 ≤ D) (hR : D ≤ 2*J^2*R) (hw : R ≤ s.width J)
    (ht : 0 < T) (_hc : 0 < C) (hr : 0 < r)
    {f : ℝ → ℂ} (hf : timeBound f T C 0) :
    ‖mult m.pos.1 f r (A i) - mult (m.fragment i R) f r (A i)‖ ≤
      boxScale J T C r * exp (-8*D) := by
  have hj := m.grid.jpos
  let M := coneConst J (T/r)*exp (-8*D)*(98*J)*(T/r)
  have hh (t : ℝ) (h : |t| ≤ T) :
      ‖evolve (Complex.I • s.K) (A i) (t/r) -
        evolve (Complex.I • fragmentH s i R) (A i) (t/r)‖ ≤ M := by
    have hu : |t/r| ≤ T/r := by rw [abs_div,abs_of_pos hr]; gcongr
    refine le_trans (change_generator m.pos.1.star_eq (fun u h' =>
      (m.generator i u hd hR hw).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cone_inc (t:=T/r) hj (h'.trans (hu.trans (le_abs_self _))))
          (exp_pos _).le) (by positivity)))) ?_
    exact mul_le_mul_of_nonneg_left hu (by unfold coneConst; positivity)
  have hh' (t : ℝ) :
      ‖evolve (Complex.I • s.K) (A i) t -
        evolve (Complex.I • fragmentH s i R) (A i) t‖ ≤ 2*J^2 := by
    refine (norm_sub_le ..).trans ?_
    rw [evolve_isometry (iskew m.pos.1.star_eq),evolve_isometry (iskew (m.fragment i R).star_eq)]
    linarith [m.norm i]
  have he := hf.pair m.pos.1 (m.fragment i R) (A i) (A i) r LinearMap.id LinearMap.id
    (M:=M) (N:=2*J^2) (by unfold M coneConst; positivity) (by positivity) hh (fun t => hh' _)
  exact he.trans_eq (by unfold M boxScale; ring)

def coefScale (J T C r : ℝ) := r*(2*J^2*boxScale J T C r)

lemma coefScale_pos (hj : 0 < J) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r) :
    0 < coefScale J T C r := by
  have := boxScale_pos hj ht hc hr
  unfold coefScale
  positivity

lemma corr_change (m : LocalDynamics s J A) (i j : s.G)
    (hd : 0 ≤ D) (hR : D ≤ 2*J^2*R) (hw : R ≤ s.width J)
    (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) :
    ‖localCorr m.pos.1 F r A i j - localCorr (m.fragment j R) F r A i j‖ ≤
      coefScale J T C r * exp (-8*D) := by
  have he (X Y Z : Op s.E) : bracket X Y - bracket X Z = bracket X (Y-Z) := by
    unfold bracket; noncomm_ring
  rw [localCorr,localCorr,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,he]
  refine (mul_le_mul_of_nonneg_left (bracket_norm ..) hr.le).trans ?_
  have h : ‖star (A i)‖ ≤ J^2 := (norm_star _).le.trans (m.norm i)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h zero_le_two)
    (m.close j hd hR hw ht hc hr hf) (norm_nonneg _) (by positivity)) hr.le).trans_eq
      (by unfold coefScale; ring)

end LocalDynamics

end Holsm
