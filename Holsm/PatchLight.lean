module

public import Holsm.Value

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

namespace Ward

variable {s : Source} {A : s.G → Op s.E} {J T C r R : ℝ} {F : ℝ → ℝ}

def reach (J T r : ℝ) := 2*J^2 + rate (J^2) 8 * (T/r)

lemma reach_pos (hj : 0 < J) (ht : 0 < T) (hr : 0 < r) : 0 < reach J T r := by
  have := rate_pos (pow_pos hj 2) 8
  unfold reach
  positivity

lemma patch_light (m : LocalDynamics s J A) (hA : ∀ i, star (A i) = A i)
    (i j : s.G) (R : ℝ) (hr : 0 < r) {t : ℝ} (ht : |t| ≤ T)
    (hd : reach J T r < sep s.d i j) :
    ‖bracket (star (A i)) (evolve (Complex.I • fragmentH s j R) (A j) (t/r))‖ ≤
      2*(J^2)^2*exp (-4*sep s.d i j) := by
  classical
  have hj := m.grid.jpos
  have h₁ (k) (h : J^2 < sep s.d i k) : Commute (A i) (confined s j R k) := by
    unfold confined
    split
    · exact (m.off k i (by rw [m.grid.sep_symm];linarith [m.pad])).symm
    · exact Commute.zero_right _
  have h₂ (h : 0 < sep s.d i j-J^2) : Commute (A i) (A j) := by
    rw [← hA i]
    exact m.commute i j (by linarith [m.pad])
  have h₃ (k) (h : sep s.d i k < sep s.d i j-J^2) :
      Commute (confined s j R k) (A j) := by
    unfold confined
    split
    · exact m.off k j (by linarith [m.pad,m.grid.tri i k j])
    · exact Commute.zero_left _
  rw [hA i]
  refine (symm_cone (m.shrink j R) (hA i) (m.norm i) (m.norm j)
    h₁ h₂ h₃ (show 0 < (8:ℝ) by norm_num) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,abs_div,abs_of_pos hr]
  have h₄ := rate_pos (pow_pos hj 2) 8
  have h₅ := (abs_nonneg t).trans ht
  unfold reach at hd
  linarith only [hd,mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hr.le) h₄.le,
    show 0 ≤ rate (J^2) 8 * (T/r) by positivity]

open Classical in
def light (s : Source) (J T r : ℝ) (i j : s.G) :=
  (if i ∈ patch s.d j (reach J T r) then (1:ℝ) else 0) + exp (-4*sep s.d j i)

lemma light_nonneg (s : Source) (J T r : ℝ) (i j : s.G) : 0 ≤ light s J T r i j := by
  unfold light; split <;> positivity

def totalLight (J T r : ℝ) := J*(1+reach J T r)^2 + 98*J

lemma light_sum (m : LocalDynamics s J A) (ht : 0 < T) (hr : 0 < r) (j : s.G) :
    ∑ i, light s J T r i j ≤ totalLight J T r := by
  classical
  simp only [light,Finset.sum_add_distrib,← Finset.sum_filter]
  simpa [totalLight] using add_le_add (m.grid.upper j _ (reach_pos m.grid.jpos ht hr).le) (sum_exp m.grid j)

lemma light_bound (m : LocalDynamics s J A) (hA : ∀ i, star (A i) = A i)
    (i j : s.G) (R : ℝ) (hr : 0 < r) {t : ℝ} (ht : |t| ≤ T) :
    ‖bracket (star (A i)) (evolve (Complex.I • fragmentH s j R) (A j) (t/r))‖ ≤
      2*(J^2)^2 * light s J T r i j := by
  unfold light
  split
  · refine (bracket_norm ..).trans ?_
    rw [hA,evolve_isometry (iskew (m.fragment j R).star_eq)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (m.norm i) zero_le_two)
      (m.norm j) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc,← sq]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (exp_pos _).le)
  · next h =>
      rw [zero_add,m.grid.sep_symm j i]
      apply patch_light m hA i j R hr ht
      rw [m.grid.sep_symm]
      exact not_le.mp (mt patch_iff.mpr h)

end Ward

end Holsm
