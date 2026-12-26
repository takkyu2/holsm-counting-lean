module

public import Holsm.Saturation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}

omit [FiniteDimensional ℂ E] in
lemma commute_sum_scaled {ι : Type} {Z : Op E} {A : ι → Op E}
    (S : Finset ι) (f : ι → ℂ) (hc : ∀ i ∈ S, Commute Z (A i)) :
    Commute Z (∑ i ∈ S, f i • A i) := by
  apply Commute.sum_right
  intro i hi
  change _ * _ = _ * _
  rw [mul_smul_comm,smul_mul_assoc,(hc i hi).eq]

def localDiff (d : G → Plane) (r J : ℝ) (n : G → Op E) (x i : G) :=
  ∑ y ∈ patch d i J, ((envelope d r (y-x)-envelope d r (i-x):ℝ):ℂ) • n y

def diffScale (J : ℝ) := J*(1+J)^2 * (64*J*J*J)

namespace Micro

lemma n_bundle (m : Micro d h n J) (r : ℝ) (x i : G) : Commute (n i) (bundle d r n x) :=
  commute_sum_scaled _ _ (fun _ _ => m.abelian _ _)

lemma q_bundle (m : Micro d h n J) (r : ℝ) (x : G) : Commute (totalQ n) (bundle d r n x) :=
  Commute.sum_left _ _ _ fun i _ => m.n_bundle r x i

lemma diff_small (m : Micro d h n J) (hr : r ∈ Ioc (0:ℝ) 1) (x i : G) :
    ‖localDiff d r J n x i‖ ≤ diffScale J*r := by
  have hj := m.grid.jpos
  have hp := hr.1
  have hh (y) (hy : y ∈ patch d i J) :
      ‖((envelope d r (y-x)-envelope d r (i-x):ℝ):ℂ) • n y‖ ≤ 64*J*r*J*J := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have hc : ‖d (y-x-(i-x))‖ ≤ J := by
      rw [sub_sub_sub_cancel_right]
      exact (m.grid.sep_symm y i).le.trans (patch_iff.mp hy)
    exact mul_le_mul ((envelope_lip m.grid hr _ _).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))) (m.amount y) (norm_nonneg _) (by positivity)
  unfold localDiff
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ hh).trans ?_)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (m.grid.upper i J hj.le) (by positivity)).trans_eq
    (by unfold diffScale; ring)

lemma diff_far (m : Micro d h n J) (hr : r ∈ Ioc (0:ℝ) 1) (x i : G)
    (hx : (1+J)/r < sep d i x) : localDiff d r J n x i = 0 := by
  have hj := m.grid.jpos
  have hu := le_div_self hj.le hr.1 hr.2
  rw [add_div] at hx
  have hi : 1/r < ‖d (i-x)‖ := by change _ < sep d i x; linarith
  refine Finset.sum_eq_zero fun y hy => ?_
  have ht : 1/r < ‖d (y-x)‖ := by
    change _ < sep d y x
    linarith [m.grid.tri i y x,patch_iff.mp hy]
  rw [envelope_support m.grid hr.1 ht,envelope_support m.grid hr.1 hi,sub_self,
    Complex.ofReal_zero,zero_smul]

lemma diff_comm (m : Micro d h n J) (r : ℝ) (x i : G) :
    bracket (h i) (bundle d r n x) = bracket (h i) (localDiff d r J n x i) := by
  let f := fun y => ((envelope d r (y-x)-envelope d r (i-x):ℝ):ℂ)
  have he : ∑ y, f y • n y =
      bundle d r n x - (envelope d r (i-x):ℂ) • totalQ n := by
    simp only [f,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,
      bundle,collect,totalQ,Finset.smul_sum]
  have hh : bracket (h i) (∑ y, f y • n y) = bracket (h i) (bundle d r n x) := by
    rw [he]
    have hq : Commute (h i) ((envelope d r (i-x):ℂ) • totalQ n) :=
      (m.conserve i).smul_right _
    unfold bracket
    rw [mul_sub,sub_mul,hq.eq]
    abel
  rw [← hh,bracket_sign,bracket_sign (h i),bracket_sum,localDiff,bracket_sum]
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro y _ hy
  have ht := m.off i y (lt_of_not_ge fun h => hy (patch_iff.mpr h))
  exact sub_eq_zero.mpr (ht.symm.smul_left _).eq

lemma diff_double (m : Micro d h n J) (r : ℝ) (x i : G) :
    bracket (bundle d r n x) (bracket (h i) (bundle d r n x)) =
      bracket (localDiff d r J n x i) (bracket (h i) (localDiff d r J n x i)) := by
  let Q := bundle d r n x
  let X := localDiff d r J n x i
  have hc : Commute Q X :=
    commute_sum_scaled _ _ fun y _ => (m.n_bundle r x y).symm
  have hh : Commute (Q-X) (h i) := by
    have he : h i * Q - Q * h i = h i * X - X * h i := m.diff_comm r x i
    change _ * _ = _ * _
    rw [sub_mul,mul_sub]
    linear_combination (norm:=noncomm_ring) -he
  have hj : Commute (Q-X) X := hc.sub_left (Commute.refl X)
  have hb := ((hh.mul_right hj).sub_right (hj.mul_right hh)).eq
  rw [m.diff_comm]
  change bracket Q (bracket (h i) X) = bracket X (bracket (h i) X)
  unfold bracket
  rw [sub_mul,mul_sub] at hb
  linear_combination (norm:=noncomm_ring) hb

end Micro

end Holsm
