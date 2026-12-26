module

public import Holsm.Frequency
public import Holsm.MeanErrors

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H A B : Op E} {r : ℝ} {x : E}

lemma response_nn (h : PositiveH H) (r : ℝ) (A : Op E) (x : E) :
    0 ≤ response h.1 r A x := by
  have hh (v : E) : 0 ≤ spect h.1 v (fun t => t/(1+(t/r)^2)) := by
    conv_lhs => rw [← spect_zero h.1 v]
    exact spect_le h _ fun _ ht => div_nonneg ht (by positivity)
  exact add_nonneg (hh _) (hh _)

lemma response_mass (h : PositiveH H) (hr : r ∈ Ioc (0:ℝ) 1) (A : Op E) (x : E) :
    response h.1 r A x ≤ ‖A x‖^2 + ‖star A x‖^2 := by
  have hh (v : E) : spect h.1 v (fun t => t/(1+(t/r)^2)) ≤ ‖v‖^2 := by
    refine (spect_le h v (v:=fun _ => 1) ?_).trans_eq (by rw [spect_const,one_mul])
    intro t ht
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1-t/r),le_div_self ht hr.1 hr.2]
  exact add_le_add (hh _) (hh _)

lemma response_sub (h : PositiveH H) (r : ℝ) (A B : Op E) (x : E) :
    response h.1 r (A-B) x ≤ 2*response h.1 r A x + 2*response h.1 r B x := by
  let f := fun t : ℝ => t/(1+(t/r)^2)
  have hs (y z : E) : spect h.1 (y-z) f ≤ 2*spect h.1 y f + 2*spect h.1 z f := by
    simp only [spect,inner_sub_right,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hh (u v : ℂ) : ‖u-v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans
        (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
    have hp : 0 ≤ f (ev h.1 i) := div_nonneg (h.nonneg i) (by positivity)
    exact (mul_le_mul_of_nonneg_left (hh _ _) hp).trans_eq (by ring)
  rw [response,response,response,star_sub,sub_apply,sub_apply]
  exact (add_le_add (hs _ _) (hs _ _)).trans_eq (by ring)

lemma response_neg (h : IsSelfAdjoint H) (r : ℝ) (A : Op E) (x : E) :
    response h r (-A) x = response h r A x := by
  simp [response,spect]

lemma response_sum {ι : Type} [Fintype ι] (h : PositiveH H) (r : ℝ)
    (A : ι → Op E) (c : ι → ℂ) (x : E) :
    response h.1 r (∑ i, c i • A i) x ≤
      Fintype.card ι * ∑ i, ‖c i‖^2 * response h.1 r (A i) x := by
  let f := fun t : ℝ => t/(1+(t/r)^2)
  have hs (a : ι → Op E) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = ‖c i‖) :
      spect h.1 ((∑ i, w i • a i) x) f ≤
      Fintype.card ι * ∑ i, ‖c i‖^2 * spect h.1 (a i x) f := by
    simp only [spect,Finset.mul_sum,sum_apply,smul_apply,inner_sum,inner_smul_right]
    rw [Finset.sum_comm (f:=fun i j => (Fintype.card ι:ℝ) * (‖c i‖^2 *
      (f (ev h.1 j) * ‖⟪basisH h.1 j,a i x⟫_ℂ‖^2)))]
    refine Finset.sum_le_sum fun j _ => ?_
    let v i := w i * ⟪basisH h.1 j,a i x⟫_ℂ
    have hh : ‖∑ i, v i‖^2 ≤ Fintype.card ι * ∑ i, ‖v i‖^2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ v) 2).trans ?_
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun i => ‖v i‖)
    have hp : 0 ≤ f (ev h.1 j) := div_nonneg (h.nonneg j) (by positivity)
    refine (mul_le_mul_of_nonneg_left hh hp).trans_eq ?_
    simp only [v,norm_mul,hw,mul_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [response,star_sum,star_smul,mul_add,Finset.sum_add_distrib]
  exact add_le_add (hs A c fun _ => rfl) (hs _ _ fun _ => norm_star _)

lemma response_first (h : PositiveH H) (r : ℝ) (A : Op E) (x : E) :
    response h.1 r A x ≤ energy H (A x) + energy H (star A x) := by
  have hh (v : E) : spect h.1 v (fun t => t/(1+(t/r)^2)) ≤ energy H v := by
    rw [h_energy h.1]
    exact spect_le h v (fun t ht => div_le_self ht (by linarith [sq_nonneg (t / r)]))
  exact add_le_add (hh _) (hh _)

lemma contact_expansion (h : PositiveH H) (A : Op E) (x : E) : energy (bracket (star A) (bracket H A)) x =
    energy H (A x) + energy H (star A x) -
    (⟪A x,A (H x)⟫_ℂ).re - (⟪star A x,star A (H x)⟫_ℂ).re := by
  have ha (y : E) : ⟪x,star A y⟫_ℂ = ⟪A x,y⟫_ℂ := by rw [star_eq_adjoint,adjoint_inner_right]
  have hb (y : E) : ⟪x,A y⟫_ℂ = ⟪star A x,y⟫_ℂ := by rw [star_eq_adjoint,adjoint_inner_left]
  have hc : (⟪x,H (A (star A x))⟫_ℂ).re = (⟪star A x,star A (H x)⟫_ℂ).re := by
    rw [← adjoint_inner_left,← star_eq_adjoint,h.1.star_eq,← adjoint_inner_left,
      ← star_eq_adjoint]
    exact inner_re_symm (𝕜:=ℂ) _ _
  simp only [energy,bracket,sub_mul,mul_sub,sub_apply,eval_mul,inner_sub_right,Complex.sub_re]
  rw [ha,ha,hc,hb]
  ring

/-- f-sum estimate with the two vector errors kept separately. Their
momentum sums are controlled by Parseval even for quasi-ground states. -/
lemma response_fsum (h : PositiveH H) (r : ℝ) (A : Op E) (hx : ‖x‖ = 1) :
    response h.1 r A x ≤ ‖bracket (star A) (bracket H A)‖ +
      ‖A x‖ * ‖A (H x)‖ + ‖star A x‖ * ‖star A (H x)‖ := by
  have he := contact_expansion h A x
  have hu := (le_abs_self _).trans (energy_abs (H:=bracket (star A) (bracket H A)) le_rfl hx)
  have hh (y z : E) := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm y z))
  rw [he] at hu
  linarith only [hu,response_first h r A x,hh (A x) (A (H x)),hh (star A x) (star A (H x))]

end Holsm
