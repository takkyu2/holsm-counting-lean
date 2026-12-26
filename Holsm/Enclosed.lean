module

public import Holsm.Reach
public import Holsm.Embed

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}
variable {D T u v α M ε : ℝ}

lemma bundle_action (hg : Grid d J) (hr : r ∈ Ioc (0:ℝ) 1) (hd : 1/r ≤ D)
    (L : Op E →ₗ[ℂ] Op E) (hm : 0 ≤ M)
    (he : ∀ i, sep d x i ≤ 1/r → ‖L (n i)‖ ≤ M) :
    ‖L (bundle d r n x)‖ ≤ 16*J^2*D^2*M := by
  have hp := hr.1
  have hu : ∑ i, envelope d r (i-x) ≤ 16*J^2*D^2 := by
    refine (bundle_weight hg hr x).trans ?_
    rw [show 16*J^2/r^2 = 16*J^2*(1/r)^2 by ring]
    gcongr
  unfold bundle collect
  rw [map_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu hm))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (envelope_pos ..)]
  by_cases hi : sep d x i ≤ 1/r
  · exact mul_le_mul_of_nonneg_left (he i hi) (envelope_pos ..)
  · rw [hg.sep_symm] at hi
    rw [envelope_support hg hp (lt_of_not_ge hi),zero_mul,zero_mul]

lemma Micro.charges_far (m : Micro d h n J) (ht : 0 < T) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : jetReach J T ≤ r*sep d x y)
    (hu : |u| ≤ (reachTime J r (sep d x y)+T)/r)
    (hv : |v| ≤ (reachTime J r (sep d x y)+T)/r)
    (i j : G) (hi : sep d x i ≤ 1/r) (hj : sep d y j ≤ 1/r) :
    ‖bracket (evolve (Complex.I • bulk h) (n i) u)
      (evolve (Complex.I • bulk h) (n j) v)‖ ≤ 2*J^2*exp (-8*sep d x y) := by
  have hp := m.grid.jpos
  have hw := (reach_width hp ht hr hd).2.1
  have he := (reach_est hp ht hr hd hu).1
  have hf := (reach_est hp ht hr hd hv).1
  have hh := mul_le_mul_of_nonneg_left ((abs_add_le (-u) v).trans_eq
    (by rw [abs_neg])) (rate_pos hp 32).le
  rw [switch_time m.bulk_star,evo_add]
  refine (m.nn_cone (by norm_num : (0:ℝ) < 32) _ _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  rw [m.grid.sep_symm] at hj
  have hw' : 64*(1/r)+32*J ≤ sep d x y := by convert hw using 1; ring
  linarith [m.grid.tri x i y,m.grid.tri i j y,sep_nn d x y]

def farCost (J : ℝ) := (16*J^2)^2*(2*J^2)

lemma Micro.bundles_far (m : Micro d h n J) (ht : 0 < T) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : jetReach J T ≤ r*sep d x y)
    (hu : |u| ≤ (reachTime J r (sep d x y)+T)/r)
    (hv : |v| ≤ (reachTime J r (sep d x y)+T)/r) :
    ‖bracket (evolve (Complex.I • bulk h) (bundle d r n x) u)
      (evolve (Complex.I • bulk h) (bundle d r n y) v)‖ ≤ farCost J * tail r (sep d x y) := by
  have hj := m.grid.jpos
  have hw := (reach_width hj ht hr hd).1
  let F (B : Op E) (t : ℝ) := (commL B).comp (evoL (bulk h) t)
  have he (i : G) (hi : sep d x i ≤ 1/r) (j : G) (hj : sep d y j ≤ 1/r) :=
    m.charges_far ht hr hd hu hv i j hi hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reach_exp hr (sep_nn d x y))
    (by unfold farCost; positivity))
  have hx (i : G) (hi : sep d x i ≤ 1/r) := bundle_action (n:=n) (x:=y) m.grid hr hw
    (F (evolve (Complex.I • bulk h) (n i) u) v)
    (show 0 ≤ 2*J^2*exp (-8*sep d x y) by positivity) fun j hj => by
      change ‖bracket (evolve _ _ _) _‖ ≤ _
      rw [bracket_flip]
      exact he i hi j hj
  refine (bundle_action (n:=n) (x:=x) m.grid hr hw
    (F (evolve (Complex.I • bulk h) (bundle d r n y) v) u)
    (show 0 ≤ 16*J^2*sep d x y^2*(2*J^2*exp (-8*sep d x y)) by positivity)
    (fun i hi => ?_)).trans_eq (by unfold farCost; ring)
  change ‖bracket (evolve _ _ _) _‖ ≤ _
  rw [bracket_flip]
  exact hx i hi

end Holsm
