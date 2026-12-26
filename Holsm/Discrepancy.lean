module

public import Holsm.Selector
public import Holsm.Continuation

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}

lemma phase_shift (x t : ℝ) : ‖phase x t - 1‖^2 ≤ 2*(|t| * |x|) := by
  have he : ‖phase x t - 1‖ ≤ |t| * |x| := by
    simpa [phase,abs_mul,mul_comm] using phase_lip (x*t) 0
  have ht : ‖phase x t - 1‖ ≤ 2 := (norm_sub_le ..).trans (by rw [phase_norm,norm_one]; norm_num)
  rw [sq]
  exact mul_le_mul ht he (norm_nonneg _) (by norm_num)

lemma phase_energy (h : PositiveH H) (x : E) (t : ℝ) :
    ‖rot H t x - x‖^2 ≤ 2 * |t| * energy H x := by
  rw [← diag_osc h.1,← (basisH h.1).sum_sq_norm_inner_right,h_energy h.1,spect,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sub_right,diag_inner,← sub_one_mul,norm_mul,mul_pow,id_eq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [abs_of_nonneg (h.nonneg i),mul_assoc] using phase_shift (ev h.1 i) t

def discrepancy (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) (x : E) : E :=
  mult h f r A x - diag h (fun t => f (t/r)) (A x)

lemma disc_osc (h : IsSelfAdjoint H) (A : Op E) (r t : ℝ) (x : E) :
    discrepancy h (fun z => phase z t) r A x = rot H (t/r) (A (rot H (-(t/r)) x - x)) := by
  have he : (fun z : ℝ => phase (z/r) t) = fun z => phase z (t/r) := by
    funext z
    simp only [phase,div_mul_eq_mul_div,mul_div_assoc]
  rw [discrepancy,mult_osc,he,diag_osc,evo_rot h.star_eq,rot_star h.star_eq,
    eval_mul,eval_mul,map_sub,map_sub]

lemma disc_time {C D T M N : ℝ} (hf : timeBound f T C D)
    (h : IsSelfAdjoint H) (A : Op E) (r : ℝ) (x : E) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hM : ∀ t : ℝ, |t| ≤ T → ‖discrepancy h (fun z => phase z t) r A x‖ ≤ M)
    (hN : ∀ t : ℝ, ‖discrepancy h (fun z => phase z t) r A x‖ ≤ N) :
    ‖discrepancy h f r A x‖ ≤ C*M+D*N := by
  let q := Sum.elim (gapAt h r) (fun i => ev h i/r)
  let v := Sum.elim (fun k : Idx E × Idx E => (line h k.1 * A * line h k.2) x)
    (fun i => -line h i (A x))
  have he (g : ℝ → ℂ) : ∑ i, g (q i) • v i = discrepancy h g r A x := by
    rw [Fintype.sum_sum_type]
    simp only [q,v,Sum.elim_inl,Sum.elim_inr,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,
      discrepancy,mult,diag,sum_apply,smul_apply]
  rw [← he]
  refine hf q v hm hn (fun t ht => ?_) (fun t => ?_)
  · rw [he (fun z => phase z t)]; exact hM _ ht
  · rw [he (fun z => phase z t)]; exact hN _

lemma fast_discrepancy {C T J : ℝ} (hf : fastTime f C) (h : PositiveH H)
    (hx : ‖x‖ ≤ 1) (ha : ‖A‖ ≤ J) (hr : 0 < r) (ht : 0 ≤ T) :
    ‖discrepancy h.1 f r A x‖ ≤
      C*(J*Real.sqrt (2*(T/r)*energy H x)) + C/(1+T)^16*(J*2) := by
  have hj := (norm_nonneg _).trans ha
  have he := h.2 x
  have hu (t : ℝ) :
      ‖discrepancy h.1 (fun z => phase z t) r A x‖ ≤ J*‖rot H (-(t/r)) x - x‖ := by
    rw [disc_osc,uiso (rot_mem h.1.star_eq _)]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  refine disc_time (hf.2 T ht) h.1 A r x (by positivity) (by positivity) ?_ ?_
  · intro t hh
    refine (hu t).trans (mul_le_mul_of_nonneg_left ?_ hj)
    apply Real.le_sqrt_of_sq_le
    refine (phase_energy h x _).trans ?_
    rw [abs_neg,abs_div,abs_of_pos hr]
    gcongr
  · intro t
    refine (hu t).trans (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) hj)
    rw [uiso (rot_mem h.1.star_eq _)]
    linarith

lemma disc_four {G : Type} [AddCommGroup G] [Fintype G] (h : IsSelfAdjoint H)
    (f : ℝ → ℂ) (r : ℝ) (A : G → Op E) (x : E) (p : AddChar G ℂ) :
    discrepancy h f r (four p A) x = four p (fun i => discrepancy h f r (A i) x) := by
  rw [discrepancy,← mult_apply,four_map,four_act,four_act]
  simp only [discrepancy,mult_apply,four,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]

end Holsm
