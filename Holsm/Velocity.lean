module

public import Holsm.CurrentNorm
public import Holsm.ContinuityEq

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

def velocity (s : Source) (B : ι → s.G → Op s.E) (ρ : ι → Plane) (q : Plane) (i : s.G) :=
  bracket s.K (cell s q ρ B i)

lemma four_velocity (s : Source) (B : ι → s.G → Op s.E) (ρ : ι → Plane) (q : Plane)
    (p : AddChar s.G ℂ) : four p (velocity s B ρ q) = bracket s.K (four p (cell s q ρ B)) := by
  simp only [velocity,four_sum,bracket,mul_smul_comm,smul_mul_assoc,smul_sub,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

lemma velocity_bound (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (ρ : ι → Plane) (q : Plane) (i : s.G) : ‖velocity s B ρ q i‖ ≤ (pad J)^2 := by
  have hj := m.atoms.grid.jpos
  have d := m.dynamics ha q ρ
  have hc : Commute (s.K - bulk s.h) (cell s q ρ B i) :=
    commute_sum_scaled _ _ fun a _ => (m.single a).exterior _
  have he : velocity s B ρ q i = ∑ j ∈ patch s.d i J, bracket (s.h j) (cell s q ρ B i) := by
    have h₀ : velocity s B ρ q i = ∑ j, bracket (s.h j) (cell s q ρ B i) := by
      rw [velocity,← bracket_sum,← bulk]
      unfold bracket
      have hh := hc.eq
      rw [sub_mul,mul_sub] at hh
      linear_combination (norm:=noncomm_ring) hh
    rw [h₀]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj' => ?_
    have ht : J < sep s.d j i := by rw [d.grid.sep_symm]; exact not_le.mp (mt patch_iff.mpr hj')
    rw [bracket,(d.off j i ht).eq,sub_self]
  rw [he]
  have hpad : 1 ≤ pad J := by linarith [pad_ge hj,d.grid.one]
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ (2*J*J^2) ?_).trans ?_)
  · exact fun j _ => (bracket_norm ..).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (m.atoms.bound j) zero_le_two) (d.norm i)
      (norm_nonneg _) (by positivity))
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (d.grid.upper _ J hj.le) (by positivity)).trans
      (le_trans ?_ (le_self_pow₀ hpad (by decide : (2:ℕ) ≠ 0)))
    exact le_add_of_nonneg_left (by have := field_pos hj; positivity)

end Ward

end Holsm
