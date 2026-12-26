module

public import Holsm.Pair

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {s : Source} {J C r : ℝ} {f g : ℝ → ℂ}

def LocalOp {s : Source} {J : ℝ} (m : Realized s J) (r : ℝ) (f : ℝ → ℂ) (x : s.G) :=
  mult m.pos.1 f r (s.probe x)

def speedRatio (J r : ℝ) := r / (1 + velocity J)
def localCost (J C r : ℝ) :=
  2*C*J + C^2*(256*amplitude J) + C^2*(1/speedRatio J r)^8*(6*J*J)

lemma ratio_pos (hj : 0 < J) (hr : 0 < r) : 0 < speedRatio J r := by
  have := velocity_pos hj
  unfold speedRatio; positivity

lemma local_cost_pos (hj : 0 < J) (hc : 0 < C) (hr : 0 < r) : 0 < localCost J C r := by
  have := amplitude_pos hj
  have := ratio_pos hj hr
  unfold localCost; positivity

lemma LocalOp.bound (m : Realized s J) (hr : 0 < r) (hf : fastTime f C) (x : s.G) :
    ‖LocalOp m r f x‖ ≤ localCost J C r := by
  have hj := m.micro.grid.jpos
  have hc := hf.1
  have := amplitude_pos hj
  have := ratio_pos hj hr
  refine (hf.bound m.pos.1 _ r).trans ?_
  unfold localCost
  exact (mul_le_mul_of_nonneg_left (s.probe_bound m x) (by positivity)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

lemma LocalOp.pair (m : Realized s J) (hr : 0 < r) (hr' : r ≤ 1)
    (hf : fastTime f C) (hg : fastTime g C) (x y : s.G) :
    ‖bracket (LocalOp m r f x) (LocalOp m r g y)‖ ≤
      localCost J C r * tail 1 (sep s.d x y)^2 := by
  let d := sep s.d x y
  have hd : 0 ≤ d := sep_nn ..
  let T := speedRatio J r*d
  have hj := m.micro.grid.jpos
  have hc := hf.1
  have hv := velocity_pos hj
  have hp := ratio_pos hj hr
  have hs : speedRatio J r ≤ 1 :=
    (div_le_self hr.le (le_add_of_nonneg_right hv.le)).trans hr'
  have ht : 0 ≤ T := mul_nonneg hp.le hd
  have ha := amplitude_pos hj
  have hab (t u : ℝ) (ht' : |t| ≤ T) (hu : |u| ≤ T) :
      velocity J * |u/r + -(t/r)| ≤ 2*d := by
    have hT : velocity J * (T/r) ≤ d := by
      unfold T speedRatio
      rw [show r/(1+velocity J)*d/r = d/(1+velocity J) by field_simp,
        ← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) hv.le) ?_
    rw [abs_neg,abs_div,abs_div,abs_of_pos hr]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right hu hr.le) (div_le_div_of_nonneg_right ht' hr.le)) hv.le)
      (by linarith)
  have hh (t : ℝ) (ht' : |t| ≤ T) (u : ℝ) (hu : |u| ≤ T) :
      ‖bracket (evolve (Complex.I • s.K) (s.probe x) (t/r))
        (evolve (Complex.I • s.K) (s.probe y) (u/r))‖ ≤ amplitude J * Real.exp (-4*d) := by
    rw [switch_time m.pos.1.star_eq,evo_add,add_comm (-(t/r))]
    refine (m.nn _ _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le)
    change _ - 8*d ≤ _
    linarith [hab t u ht' hu]
  refine (multi_pair m.pos.1 r hf hg ht (by positivity) hh).trans ?_
  rw [localCost,add_mul,add_mul]
  refine add_le_add (le_add_of_nonneg_of_le (by positivity) ?_) ?_
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (rapid_exp hd) ha.le) (sq_nonneg C)).trans_eq (by ring)
  · have hh := fast_tail hp hs hd
    rw [show C^2/(1+T)^16 = C^2 * (1/(1+speedRatio J r*d)^16) by unfold T; ring]
    refine (mul_le_mul (d:=6*J*J) (mul_le_mul_of_nonneg_left hh (sq_nonneg C)) ?_
      (by positivity) (by positivity)).trans_eq ?_
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (s.probe_bound m x) (by norm_num))
        (s.probe_bound m y) (norm_nonneg _) (by positivity)
    · unfold d; ring

lemma LocalOp.star_eq (m : Realized s J) (r : ℝ) (f : ℝ → ℂ) (x : s.G) :
    star (LocalOp m r f x) = LocalOp m r (flipF f) x := by
  rw [LocalOp,mult_star,s.probe_star m]; rfl

lemma LocalOp.one (m : Realized s J) (r : ℝ) : LocalOp m r (fun _ => 1) = s.probe := by
  funext x
  simp only [LocalOp,mult,one_smul,sandwich]

end Holsm
