module

public import Holsm.Dipole

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}

def doubleScale (J : ℝ) := J*(2+J)^2 * (4*J*(diffScale J)^2)

lemma double_pos (hj : 0 < J) : 0 < doubleScale J := by
  unfold doubleScale diffScale; positivity

lemma Micro.double_sum (m : Micro d h n J) (hr : r ∈ Ioc (0:ℝ) 1) (x : G) :
    ‖bracket (bundle d r n x) (bracket (bulk h) (bundle d r n x))‖ ≤ doubleScale J := by
  let A (i) := bracket (bundle d r n x) (bracket (h i) (bundle d r n x))
  have hj := m.grid.jpos
  have hp := hr.1
  have hd : 0 < diffScale J := by unfold diffScale; positivity
  have hu (i) : ‖A i‖ ≤ 4*J*(diffScale J*r)^2 := by
    rw [show A i = _ from m.diff_double r x i]
    exact (bracket_norm ..).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (m.diff_small hr x i) zero_le_two)
      ((bracket_norm ..).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (m.bound _) zero_le_two) (m.diff_small hr x i)
          (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hf (i) (hi : (1+J)/r < ‖d i‖) : ‖A (i+x)‖ = 0 := by
    have ht : (1+J)/r < sep d (i+x) x := by simpa [sep] using hi
    rw [show A (i+x) = _ from m.diff_double r x (i+x),m.diff_far hr x _ ht]
    simp [bracket]
  have he : bracket (bundle d r n x) (bracket (bulk h) (bundle d r n x)) = ∑ i, A i := by
    rw [bulk,bracket_sum]
    rw [bracket,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    rfl
  rw [he]
  refine (norm_sum_le ..).trans ?_
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun i => ‖A i‖)]
  exact (m.grid.small_sum hr (by positivity : 0 ≤ 1+J) (by positivity)
    hf (fun i => hu (i+x))).trans_eq (by unfold doubleScale; field_simp; ring)

namespace Source

variable {s : Source}

lemma probe_commute {Z : Op s.E} (hc : ∀ i ∈ s.inside, Commute Z (s.n i))
    (i : s.G) : Commute Z (s.probe i) := by
  classical
  unfold probe
  split
  · exact hc _ ‹_›
  · exact Commute.zero_right _

lemma probe_frame (m : Realized s J) (r : ℝ) (x : s.G) :
    bracket s.K (bundle s.d r s.probe x) = bracket (bulk s.h) (bundle s.d r s.probe x) := by
  obtain ⟨W,Z,he,_,hc,_,hw⟩ := m.cut
  have hz : Commute Z (bundle s.d r s.probe x) :=
    commute_sum_scaled _ _ fun i _ => probe_commute (fun j _ => (hc j).2) i
  have ha : Commute W (bundle s.d r s.probe x) :=
    commute_sum_scaled _ _ fun i _ => probe_commute (fun j hj => (hw j hj j
      (by
        rw [m.micro.grid.sep_self]
        exact div_nonneg ((side_pos _).le.trans (le_max_left ..)) m.micro.grid.jpos.le)).2) i
  rw [he]
  unfold bracket
  rw [add_mul,add_mul,mul_add,mul_add,hz.eq,ha.eq]
  abel

lemma probe_double (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1) (x : s.G)
    (he : bundle s.d r s.probe x = bundle s.d r s.n x) :
    ‖bracket (bundle s.d r s.probe x) (bracket s.K (bundle s.d r s.probe x))‖ ≤
      doubleScale J := by
  rw [probe_frame m,he]
  exact m.micro.double_sum hr x

end Source

end Holsm
