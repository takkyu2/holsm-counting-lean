module

public import Holsm.Intensity

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

section
variable {A : Type} [CStarAlgebra A] {G : A} {t C : ℝ}

lemma evolve_d (G H : A) (t : ℝ) :
    HasDerivAt (evolve G H) (evolve G (bracket G H) t) t := by
  have h := ((hasDerivAt_exp_smul_const G t).mul_const H).fun_mul
    (hasDerivAt_exp_smul_const' (-G) t)
  convert h using 1
  · rfl
  unfold bracket evolve
  noncomm_ring

lemma orbit_increment (hg : star G = -G) (ht : 0 ≤ t) (H : A) :
    ‖evolve G H t - H‖ ≤ ‖bracket G H‖ * t := by
  have hh := step_bound (evolve_d G H) (continuous_iff_continuousAt.mpr fun x =>
    (evolve_d G (bracket G H) x).continuousAt) ht (fun s _ => (evolve_isometry hg _ s).le)
  rwa [evolve_zero] at hh

lemma orbit_second (hg : star G = -G) (ht : 0 ≤ t) (H : A)
    (hh : ‖bracket G (bracket G H)‖ ≤ C) :
    ‖evolve G H t - H - t • bracket G H‖ ≤ C * t^2 := by
  let D := bracket G H
  have he (s : ℝ) : HasDerivAt (fun u => evolve G H u - u • D) (evolve G D s - D) s := by
    simpa [D] using (evolve_d G H s).fun_sub ((hasDerivAt_id' s).smul_const D)
  have hc : Continuous (fun u => evolve G D u - D) :=
    (continuous_iff_continuousAt.mpr fun s => (evolve_d G D s).continuousAt).sub continuous_const
  have hp := (norm_nonneg _).trans hh
  have ha := step_bound he hc ht (C:=C*t)
    (fun s hs => (orbit_increment hg hs.1 D).trans (mul_le_mul hh hs.2 hs.1 hp))
  dsimp only [D] at ha
  rw [evolve_zero,zero_smul,sub_zero,sub_right_comm,mul_assoc,← sq] at ha
  exact ha

end

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {G H P Q : Op E} {t C r : ℝ}

lemma square_energy (H P : Op E) (v : E) :
    energy (star P * H * P) v = energy H (P v) := by
  rw [energy,energy,eval_mul,eval_mul,star_eq_adjoint,adjoint_inner_right]

lemma orbit_force (h : PositiveH H) (hg : star G = -G) (ht : 0 ≤ t)
    (hh : ‖bracket G (bracket G H)‖ ≤ C) (x : E) :
    -(t*energy (bracket G H) x) ≤ energy H x + C*t^2*‖x‖^2 := by
  have he := orbit_second hg ht H hh
  have hf := (le_abs_self _).trans ((energy_norm _ x).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
  have hh' : 0 ≤ energy (evolve G H t) x := by
    have hu := unitary_t hg t
    have hb : NormedSpace.exp (t • (-G)) = star (NormedSpace.exp (t • G)) := by
      rw [NormedSpace.star_exp,star_smul,hg,star_trivial]
    rw [evolve,hb,← star_star (NormedSpace.exp (t • G))]
    rw [star_star (star _),square_energy]
    exact h.2 _
  rw [show energy (evolve G H t - H - t • bracket G H) x =
    energy (evolve G H t) x - energy H x - t*energy (bracket G H) x by
      simp [energy,← Complex.coe_smul]] at hf
  linarith

lemma herm_bound (h : IsSelfAdjoint H) (hc : 0 ≤ C)
    (hv : ∀ x : E, |energy H x| ≤ C*‖x‖^2) : ‖H‖ ≤ C := by
  rw [← diag_self h]
  apply diag_bound h hc
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  simpa only [eig_energy (apply_basis h i),(basisH h).orthonormal.norm_eq_one,one_pow,mul_one]
    using hv (basisH h i)

lemma force_bound (h : PositiveH H) (hg : star G = -G) (ht : 0 < t)
    (hh : ‖bracket G (bracket G H)‖ ≤ C) (hp : ‖P‖ ≤ 1)
    (he : ∀ x, energy H (P x) ≤ t^2*‖x‖^2) :
    ‖star P * bracket G H * P‖ ≤ (1+C)*t := by
  have hc := (norm_nonneg _).trans hh
  have hb : IsSelfAdjoint (star P * bracket G H * P) := by
    change star _ = _
    simp only [star_mul,star_star,bracket,star_sub,hg,h.1.star_eq,neg_mul,mul_neg,
      neg_sub_neg,mul_assoc]
  refine herm_bound hb (by positivity) fun x => ?_
  rw [square_energy,abs_le]
  have hf : ‖bracket (-G) (bracket (-G) H)‖ ≤ C := by
    rw [show bracket (-G) (bracket (-G) H) = bracket G (bracket G H) by unfold bracket; noncomm_ring]
    exact hh
  have ha := orbit_force h hg ht.le hh (P x)
  have hb' := orbit_force h (by rw [star_neg,hg]) ht.le hf (P x)
  rw [show bracket (-G) H = -bracket G H by unfold bracket; noncomm_ring,
    show energy (-bracket G H) (P x) = -energy (bracket G H) (P x) by simp [energy]] at hb'
  have hz := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (act_contract hp x) 2) (show 0 ≤ C*t^2 by positivity)
  constructor <;> apply le_of_mul_le_mul_left _ ht <;> linarith only [ha,hb',he x,hz]

end Holsm
