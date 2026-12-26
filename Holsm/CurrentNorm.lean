module

public import Holsm.CurrentLocal
public import Holsm.PhaseSlope

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

def magnitude (J : ℝ) := 2*slopeCost J
def fieldBound (J : ℝ) := J*(1+J)^2 * (J*(magnitude J * J))
def pad (J : ℝ) := 2*J + fieldBound J + 2*J*fieldBound J + J*(1+J)^2*(2*J*J^2)

lemma mag_pos (hj : 0 < J) : 0 < magnitude J := by
  unfold magnitude slopeCost; positivity
lemma field_pos (hj : 0 < J) : 0 < fieldBound J := by
  have := mag_pos hj
  unfold fieldBound; positivity
lemma pad_ge (hj : 0 < J) : 2*J ≤ pad J := by
  have := field_pos hj
  unfold pad
  exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))
lemma pad_pos (hj : 0 < J) : 0 < pad J := by linarith [pad_ge hj]

lemma potential_bound (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (h : size s J c (magnitude J)) (i : s.G) : ‖potential s J B c i‖ ≤ fieldBound J := by
  have hj := m.atoms.grid.jpos
  have hm := mag_pos hj
  refine (norm_sum_le ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (J*(magnitude J*J)) ?_).trans ?_
  · intro k hk
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (magnitude J*J) ?_).trans ?_)
    · intro a _
      rw [norm_smul]
      exact mul_le_mul (h i k (patch_iff.mp hk) a) ((m.single a).bound _) (norm_nonneg _) hm.le
    · rw [nsmul_eq_mul,Finset.card_univ]
      exact mul_le_mul_of_nonneg_right ha (by positivity)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (m.atoms.grid.upper i _ hj.le) (by positivity)

lemma current_bound (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (h : size s J c (magnitude J)) (i : s.G) : ‖current s J B c i‖ ≤ 2*J*fieldBound J := by
  have hj := m.atoms.grid.jpos
  exact (bracket_norm ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left (m.atoms.bound i)
    zero_le_two) (potential_bound m ha h i) (norm_nonneg _) (by positivity))

lemma dynamics (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (h : size s J c (magnitude J)) : LocalDynamics s (pad J) (current s J B c) := by
  have hj := m.atoms.grid.jpos
  have hh := pad_ge hj
  have ht : J ≤ pad J := by linarith
  refine ⟨m.atoms.grid.increase ht,m.pos,m.unit,?_,fun _ _ hf => current_far m (hh.trans_lt hf) _,
    m.atoms.herm,fun i => (m.atoms.bound i).trans ht,fun i j hf => m.atoms.disjoint i j
      (ht.trans_lt hf),fun _ _ hf => current_off m (hh.trans_lt hf) _,
    fun _ hh => current_wall m hh ht⟩
  intro i
  have hu : 1 ≤ pad J := m.atoms.grid.one.trans ht
  refine (current_bound m ha h _).trans (le_trans ?_ (le_self_pow₀ hu (by decide : (2:ℕ) ≠ 0)))
  have := field_pos hj
  unfold pad
  linarith [show 0 ≤ J*(1+J)^2*(2*J*J^2) by positivity]

end Ward

end Holsm
