module

public import Holsm.Definitions

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Real

namespace Holsm

/- Adapted from Pinch.Defs, Pinch.Evolution, and Pinch.Range in takkyu2/master-pinch-lean. -/
/-- Real-time conjugation. The generator G is i times a self-adjoint Hamiltonian. -/
def evolve {A : Type*} [CStarAlgebra A] (G B : A) (t : ℝ) := NormedSpace.exp (t • G) * B * NormedSpace.exp (t • (-G))

/-- Terms in P sum to iH. N i covers all generators failing to commute with X i.
The distance to B drops by at most R in one such step. -/
def ShortRange {ι A : Type*} [CStarAlgebra A] (X : ι → A) (B : A)
    (P : Finset ι) (N : ι → Finset ι) (d : ι → ℝ) (J L R : ℝ) :=
  ‖B‖ ≤ J ∧ ∀ i, star (X i) = -X i ∧ ‖X i‖ ≤ J ∧ (0 < d i → X i * B = B * X i) ∧ N i ⊆ P ∧ ((N i).card : ℝ) ≤ L ∧
    (∀ j ∈ P, j ∉ N i → X i * X j = X j * X i) ∧ ∀ j ∈ N i, d i ≤ d j + R
/-- Coefficient of time in the distance-weighted exponential bound. -/
def speed (J L R : ℝ) := 2*J*L*exp R

variable {A : Type*} [CStarAlgebra A] {G X Y B P Q : A} {t : ℝ}

lemma unitary_t (h : star G = -G) (t : ℝ) : NormedSpace.exp (t • G) ∈ unitary A := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by simp [star_smul,h]))

lemma evolve_isometry (h : star G = -G) (B : A) (t : ℝ) :
    ‖evolve G B t‖ = ‖B‖ := by
  have hn : star (-G) = -(-G) := by rw [star_neg,h]
  exact (CStarRing.norm_mul_coe_unitary _ ⟨_,unitary_t hn t⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨_,unitary_t h t⟩ B)

lemma evolve_zero (G B : A) : evolve G B 0 = B := by
  simp [evolve]

lemma evolve_ode (G B : A) (t : ℝ) :
    HasDerivAt (evolve G B) (bracket G (evolve G B t)) t := by
  have h := ((hasDerivAt_exp_smul_const' G t).mul_const B).fun_mul
    (hasDerivAt_exp_smul_const (-G) t)
  convert h using 1
  · rfl
  unfold bracket evolve
  noncomm_ring

lemma moving_frame {f : ℝ → A}
    (hf : HasDerivAt f (bracket P (f t) + Y) t) :
    HasDerivAt (fun s => evolve (-P) (f s) s) (evolve (-P) Y t) t := by
  unfold evolve
  simp only [neg_neg]
  have h := ((hasDerivAt_exp_smul_const (-P) t).fun_mul hf).fun_mul
    (hasDerivAt_exp_smul_const' P t)
  convert h using 1
  unfold bracket
  noncomm_ring

lemma separate_far (h : X * P = P * X) (B : A) :
    bracket X (bracket (P+Q) B) =
      bracket P (bracket X B) + bracket X (bracket Q B) := by
  have hh : bracket X P = 0 := sub_eq_zero.mpr h
  calc
    _ = bracket P (bracket X B) + bracket X (bracket Q B) + bracket (bracket X P) B := by
      unfold bracket
      noncomm_ring
    _ = _ := by rw [hh]; simp [bracket]

/-- Remove all terms commuting with the probe before taking norms. -/
lemma local_ode (h : X * P = P * X) (he : P + Q = G) (B : A) (t : ℝ) :
    HasDerivAt (fun s => evolve (-P) (bracket X (evolve G B s)) s)
      (evolve (-P) (bracket X (bracket Q (evolve G B t))) t) t := by
  apply moving_frame
  rw [← separate_far h,he]
  exact ((evolve_ode G B t).const_mul X).sub ((evolve_ode G B t).mul_const X)

lemma bracket_norm (X B : A) : ‖bracket X B‖ ≤ 2 * ‖X‖ * ‖B‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le X B) (norm_mul_le B X)).trans_eq
    (by ring))

lemma bracket_sum {ι : Type*} (X : ι → A) (N : Finset ι) (B : A) :
    bracket (∑ j ∈ N, X j) B = ∑ j ∈ N, bracket (X j) B := by
  simp [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

variable {ι A : Type*} [CStarAlgebra A] {X : ι → A} {B : A}
    {P : Finset ι} {N : ι → Finset ι} {d : ι → ℝ} {J L R t : ℝ}

lemma ShortRange.skew (h : ShortRange X B P N d J L R) (s : Finset ι) :
    star (∑ j ∈ s, X j) = -(∑ j ∈ s, X j) := by
  rw [star_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (h.2 i).1

lemma ShortRange.trivial (h : ShortRange X B P N d J L R) (i : ι) (t : ℝ) :
    ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ ≤ 2*J^2 := by
  have hi := (h.2 i).2.1
  refine (bracket_norm _ _).trans ?_
  rw [evolve_isometry (h.skew P),sq,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) h.1
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans h.1))

variable [DecidableEq ι]

def frame (X : ι → A) (B : A) (P : Finset ι) (N : ι → Finset ι)
    (d : ι → ℝ) (t : ℝ) (i : ι) :=
  exp (d i) • evolve (-(∑ j ∈ P \ N i, X j))
    (bracket (X i) (evolve (∑ j ∈ P, X j) B t)) t

def frameD (X : ι → A) (B : A) (P : Finset ι) (N : ι → Finset ι)
    (d : ι → ℝ) (t : ℝ) (i : ι) :=
  exp (d i) • evolve (-(∑ j ∈ P \ N i, X j))
    (bracket (X i) (bracket (∑ j ∈ N i, X j) (evolve (∑ j ∈ P, X j) B t))) t

omit [DecidableEq ι] in
lemma ShortRange.skew_neg (h : ShortRange X B P N d J L R) (s : Finset ι) :
    star (-(∑ j ∈ s, X j)) = -(-(∑ j ∈ s, X j)) := by rw [star_neg,h.skew]

lemma ShortRange.frame_norm (h : ShortRange X B P N d J L R) (i : ι) (t : ℝ) :
    ‖frame X B P N d t i‖ = exp (d i) * ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ := by
  rw [frame,norm_smul,Real.norm_of_nonneg (exp_pos _).le,evolve_isometry (h.skew_neg _)]

lemma ShortRange.ode (h : ShortRange X B P N d J L R) (t : ℝ) :
    HasDerivAt (frame X B P N d) (frameD X B P N d t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  obtain ⟨_,_,_,hN,_,hc,_⟩ := h.2 i
  have he : X i * (∑ j ∈ P \ N i, X j) = (∑ j ∈ P \ N i, X j) * X i := by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj =>
      hc j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  exact (local_ode he (Finset.sum_sdiff hN) B t).const_smul (exp (d i))

variable [Fintype ι]

lemma ShortRange.origin (h : ShortRange X B P N d J L R) :
    ‖frame X B P N d 0‖ ≤ 2*J^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [h.frame_norm]
  rcases le_or_gt (d i) 0 with hd|hd
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hd)).trans
      (h.trivial i 0)
  · rw [evolve_zero,bracket,(h.2 i).2.2.1 hd,sub_self,norm_zero,mul_zero]
    positivity

lemma ShortRange.neighbors (h : ShortRange X B P N d J L R) (i : ι) (t : ℝ) :
    exp (d i) * ‖bracket (∑ j ∈ N i, X j) (evolve (∑ j ∈ P, X j) B t)‖ ≤
      L * (exp R * ‖frame X B P N d t‖) := by
  obtain ⟨_,_,_,_,hc,_,hd⟩ := h.2 i
  rw [bracket_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ N i, exp R * ‖frame X B P N d t‖ := by
      refine Finset.sum_le_sum fun j hj => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (frame X B P N d t) j) (exp_pos _).le)
      rw [h.frame_norm,← mul_assoc,← exp_add,add_comm R]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hd j hj)) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma ShortRange.deriv_bound (h : ShortRange X B P N d J L R)
    (hJ : 0 < J) (hL : 0 < L) (t : ℝ) :
    ‖frameD X B P N d t‖ ≤ speed J L R * ‖frame X B P N d t‖ := by
  unfold speed
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [frameD,norm_smul,Real.norm_of_nonneg (exp_pos _).le,evolve_isometry (h.skew_neg _)]
  refine (mul_le_mul_of_nonneg_left (bracket_norm _ _) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.2 i).2.1 (by norm_num))
    (h.neighbors i t) (by positivity) (by positivity)).trans_eq ?_
  ring

lemma ShortRange.cone (h : ShortRange X B P N d J L R)
    (hJ : 0 < J) (hL : 0 < L) (ht : 0 ≤ t) (i : ι) :
    ‖bracket (X i) (evolve (∑ j ∈ P, X j) B t)‖ ≤
      2*J^2 * min 1 (exp (speed J L R * t - d i)) := by
  have he := norm_le_gronwallBound_of_norm_deriv_right_le (f:=frame X B P N d)
    (f':=frameD X B P N d) (a:=0) (b:=t) (K:=speed J L R) (ε:=0)
    (fun x _ => (h.ode x).continuousAt.continuousWithinAt)
    (fun x _ => (h.ode x).hasDerivWithinAt) h.origin
    (fun x _ => by rw [add_zero]; exact h.deriv_bound hJ hL x) t ⟨ht,le_rfl⟩
  rw [gronwallBound_ε0,sub_zero] at he
  have hh := (norm_le_pi_norm (frame X B P N d t) i).trans he
  rw [h.frame_norm,mul_comm (exp _)] at hh
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one,exp_sub,← mul_div_assoc]
  exact le_min (h.trivial i t) ((le_div_iff₀ (exp_pos _)).mpr hh)

end Holsm
