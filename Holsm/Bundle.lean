module

public import Holsm.Variance

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Translate the same real packet to each center. -/
def collect (f : G → ℝ) (A : G → V) (x : G) := ∑ i, (f (i-x):ℂ) • A i

lemma collect_four (f : G → ℝ) (A : G → V) (p : AddChar G ℂ) :
    four p (collect f A) = raw f p • four p A := by
  rw [four,four,smul_comm (raw f p)]
  congr 1
  simp only [collect,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raw,Finset.sum_smul]
  apply Fintype.sum_equiv (Equiv.subLeft i)
  intro j
  simp only [Equiv.subLeft_apply,← mul_smul]
  congr 1
  rw [mul_right_comm,← p.map_add_eq_mul,show i-j + -i = -j by abel]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma collect_parse (f : G → ℝ) (A : G → Op E) (D : Op E) (x : E) :
    ∑ i, ‖D (collect f A i x)‖^2 =
      ∑ p : AddChar G ℂ, ‖raw f p‖^2 * ‖D (four p A x)‖^2 := by
  rw [← four_parseval]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : D (four p (fun i => collect f A i x)) = four p (fun i => D (collect f A i x)) :=
    four_map D.toLinearMap p (fun i => collect f A i x)
  rw [← he,← four_act,collect_four]
  simp only [smul_apply,map_smul,norm_smul,mul_pow]

lemma collect_herm (f : G → ℝ) {A : G → Op E} (ha : ∀ i, star (A i) = A i)
    (x : G) : IsSelfAdjoint (collect f A x) := by
  change star _ = _
  simp only [collect,star_sum,star_smul,Complex.star_def,Complex.conj_ofReal,ha]

def bundle (d : G → Plane) (r : ℝ) (A : G → Op E) (x : G) :=
  collect (envelope d r) A x

lemma bundle_weight {d : G → Plane} {J r : ℝ} (h : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1)
    (x : G) : ∑ i, envelope d r (i-x) ≤ 16*J^2/r^2 := by
  have hj := h.jpos
  refine (Equiv.sum_comp (Equiv.subRight x) (envelope d r)).le.trans ?_
  refine (h.small_sum hr zero_le_one (by positivity : 0 ≤ 4*J)
    (fun _ => envelope_support h hr.1) (envelope_bound h hr)).trans_eq ?_
  ring

lemma bundle_norm {d : G → Plane} {J r : ℝ} {A : G → Op E} (h : Grid d J)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : ∀ i, ‖A i‖ ≤ J) (x : G) :
    ‖bundle d r A x‖ ≤ 16*J^3/r^2 := by
  unfold bundle collect
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ i, envelope d r (i-x)*J := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (envelope_pos ..)]
      exact mul_le_mul_of_nonneg_left (ha _) (envelope_pos ..)
    _ ≤ 16*J^2/r^2 * J := by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (bundle_weight h hr _) h.jpos.le
    _ = _ := by ring

end Holsm
