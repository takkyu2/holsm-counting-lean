module

public import Holsm.Wall

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

def reach (J : ℝ) := 16*J^2
def velocity (J : ℝ) := rate J (reach J)+1
def amplitude (J : ℝ) := 2*J^2*exp (reach J*J) + 4*J^3

variable {J : ℝ} {s : Source}

lemma reach_pos (hj : 0 < J) : 0 < reach J := by unfold reach; positivity
lemma velocity_pos (hj : 0 < J) : 0 < velocity J :=
  add_pos (rate_pos hj _) one_pos
lemma amplitude_pos (hj : 0 < J) : 0 < amplitude J := by unfold amplitude; positivity

lemma boundary_decay {L t d : ℝ} (hj : 1 ≤ J) (hl : 0 ≤ L) (ht : 0 ≤ t) (hd : d ≤ J*L) :
    L*(2*J^2*exp (rate J (reach J)*t-reach J*(L/J))) * t ≤
    2*J^2*exp (velocity J*t-8*d) := by
  have hj' : 0 < J := by linarith
  have he : reach J*(L/J) = 16*J*L := by unfold reach; field_simp
  rw [he]
  calc
    _ ≤ exp L*(2*J^2*exp (rate J (reach J)*t-16*J*L)) * exp t := by
      gcongr <;> linarith [add_one_le_exp L,add_one_le_exp t]
    _ = 2*J^2*exp (L+(rate J (reach J)*t-16*J*L)+t) := by simp only [exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp,velocity]
      nlinarith

lemma Realized.interior (m : Realized s J) {i : s.G} (hi : i ∈ s.inside)
    (j : s.G) (t : ℝ) :
    ‖evolve (Complex.I • s.K) (s.n i) t - evolve (Complex.I • bulk s.h) (s.n i) t‖ ≤
      2*J^2*exp (velocity J * |t| - 8*sep s.d j i) := by
  obtain ⟨W,Z,hK,_,hz,hw,hf⟩ := m.cut
  have hl := side_pos s.G
  have hj := m.micro.grid.jpos
  let M := max (side s.G) (‖s.d‖/J)
  have hM : side s.G ≤ M := le_max_left _ _
  have hd : sep s.d j i ≤ J*M :=
    (norm_le_pi_norm s.d (j-i)).trans ((div_le_iff₀' hj).mp (le_max_right _ _))
  refine (m.micro.wall_diff m.pos.1.star_eq hK hz hw (by positivity) (hf i hi)
    (reach_pos hj) t).trans ?_
  refine le_trans ?_ (boundary_decay m.micro.grid.one (hl.le.trans hM) (abs_nonneg _) hd)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity))
    (abs_nonneg _)

lemma Realized.nn (m : Realized s J) (j i : s.G) (t : ℝ) :
    ‖bracket (s.probe j) (evolve (Complex.I • s.K) (s.probe i) t)‖ ≤
      amplitude J * exp (velocity J * |t| - 8*sep s.d j i) := by
  classical
  have hj := m.micro.grid.jpos
  have ha := amplitude_pos hj
  by_cases hi : i ∈ s.inside
  · by_cases hj' : j ∈ s.inside
    · simp only [Source.probe,ite_eq_left hi,ite_eq_left hj']
      let X := evolve (Complex.I • s.K) (s.n i) t
      let Y := evolve (Complex.I • bulk s.h) (s.n i) t
      have h1 : ‖bracket (s.n j) Y‖ ≤ 2*J^2*exp (reach J*J) *
          exp (velocity J * |t| - 8*sep s.d j i) := by
        refine (m.micro.nn_cone (reach_pos hj) t j i).trans ?_
        rw [mul_assoc (2*J^2),← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        have h2 : 8 ≤ reach J := by unfold reach; nlinarith [m.micro.grid.one]
        unfold velocity
        nlinarith [mul_le_mul_of_nonneg_right h2 (sep_nn s.d j i),abs_nonneg t]
      have h2 : ‖bracket (s.n j) (X-Y)‖ ≤ 4*J^3*exp (velocity J * |t| - 8*sep s.d j i) := by
        refine (bracket_norm ..).trans ?_
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (m.micro.amount j) (by norm_num))
          (m.interior hi j t) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      rw [amplitude,add_mul]
      have he : bracket (s.n j) X = bracket (s.n j) Y + bracket (s.n j) (X-Y) := by
        unfold bracket; noncomm_ring
      change ‖bracket (s.n j) X‖ ≤ _
      rw [he]
      exact (norm_add_le ..).trans (add_le_add h1 h2)
    · simp only [Source.probe,ite_eq_right hj',bracket,zero_mul,mul_zero,sub_zero,norm_zero]
      positivity
  · simp only [Source.probe,ite_eq_right hi,evolve,mul_zero,zero_mul,bracket,sub_zero,norm_zero]
    positivity

end Holsm
