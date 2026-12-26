module

public import Holsm.Cone

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {A : Type*} [CStarAlgebra A] {U V X Y G F : A} {t : ℝ}

lemma uleft (h : U ∈ unitary A) (X : A) : ‖U * X‖ = ‖X‖ :=
  CStarRing.norm_coe_unitary_mul ⟨_,h⟩ _

lemma uright (h : U ∈ unitary A) (X : A) : ‖X * U‖ = ‖X‖ :=
  CStarRing.norm_mul_coe_unitary _ ⟨_,h⟩

lemma ucancel (h : U ∈ unitary A) (X : A) : U * (star U * X) = X := by
  rw [← mul_assoc, Unitary.mul_star_self_of_mem h, one_mul]

lemma scancel (h : U ∈ unitary A) (X : A) : star U * (U * X) = X := by
  rw [← mul_assoc, Unitary.star_mul_self_of_mem h, one_mul]

lemma ustar_comm (h : U ∈ unitary A) (hc : Commute U X) : Commute (star U) X := by
  change _ * _ = _ * _
  calc
    _ = star U * (X * U) * star U := by
      rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem h, mul_one]
    _ = X * star U := by rw [← hc.eq, scancel h]

lemma ucomm_iff (h : U ∈ unitary A) : U * X * star U = Y ↔ U * X = Y * U := by
  constructor
  · rintro rfl
    rw [mul_assoc,Unitary.star_mul_self_of_mem h,mul_one]
  · intro he
    rw [he,mul_assoc,Unitary.mul_star_self_of_mem h,mul_one]

lemma uconj_mul (h : U ∈ unitary A) (X Y : A) :
    U * (X * Y) * star U = (U*X*star U) * (U*Y*star U) := by
  simp only [mul_assoc, scancel h]

lemma unitary_dist (h : U ∈ unitary A) (k : V ∈ unitary A) (X : A) :
    ‖U * X * star U - V * X * star V‖ ≤ 2 * ‖U - V‖ * ‖X‖ := by
  rw [show U * X * star U - V * X * star V =
      ((U-V) * X) * star U + V * (X * (star U - star V)) by noncomm_ring]
  refine (norm_add_le ..).trans ?_
  rw [uright (Unitary.star_mem h),uleft k,← star_sub]
  exact (add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by rw [norm_star]; ring)

lemma iskew (h : star X = X) : star (Complex.I • X) = -(Complex.I • X) := by
  rw [star_smul,Complex.star_def,Complex.conj_I,h,neg_smul]

lemma rot_mem (h : star X = X) (t : ℝ) : rot X t ∈ unitary A :=
  unitary_t (iskew h) t

lemma rot_star (h : star X = X) (t : ℝ) :
    star (rot X t) = rot X (-t) := by
  rw [rot,NormedSpace.star_exp,star_smul,star_trivial,iskew h,rot,neg_smul,smul_neg]

@[simp] lemma rot_zero (X : A) : rot X 0 = 1 := by simp [rot]

lemma rot_neg (X : A) (t : ℝ) : rot (-X) t = rot X (-t) := by simp [rot]

lemma rot_add (hc : Commute X Y) (t : ℝ) : rot (X+Y) t = rot X t * rot Y t := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  simp only [rot,smul_add]
  exact NormedSpace.exp_add_of_commute
    ((((hc.smul_left _).smul_right _).smul_left _).smul_right _)

lemma rot_comm (hc : Commute X Y) (t : ℝ) : Commute (rot X t) Y :=
  ((hc.smul_left Complex.I).smul_left t).exp_left

lemma rot_cov (he : U * X = Y * U) (t : ℝ) : U * rot X t = rot Y t * U := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact SemiconjBy.exp_right (by
    change U * (t • (Complex.I • X)) = (t • (Complex.I • Y)) * U
    rw [mul_smul_comm,mul_smul_comm,he,smul_mul_assoc,smul_mul_assoc])

lemma rot_cont (X : A) : Continuous (rot X) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  unfold rot
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

lemma evo_cont (G X : A) : Continuous (evolve G X) :=
  continuous_iff_continuousAt.mpr fun t => (evolve_ode G X t).continuousAt

lemma evo_rot (h : star X = X) (Y : A) (t : ℝ) :
    evolve (Complex.I • X) Y t = rot X t * Y * star (rot X t) := by
  rw [rot_star h]
  simp only [evolve,rot,neg_smul,smul_neg]

lemma evo_add (G X : A) (s t : ℝ) :
    evolve G (evolve G X s) t = evolve G X (t+s) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  simp only [evolve, add_smul]
  rw [NormedSpace.exp_add_of_commute (((Commute.refl G).smul_left t).smul_right s),
      add_comm (t • -G), NormedSpace.exp_add_of_commute
      (((Commute.refl (-G)).smul_left s).smul_right t)]
  simp only [mul_assoc]

lemma evo_cancel (G X : A) (t : ℝ) : evolve (-G) (evolve G X t) t = X := by
  have he (Y : A) : evolve (-G) Y t = evolve G Y (-t) := by
    simp [evolve,neg_smul]
  rw [he,evo_add,neg_add_cancel,evolve_zero]

lemma evo_comm (h : Commute U G) (Y : A) (t : ℝ) :
    U * evolve G Y t = evolve G (U * Y) t := by
  rw [evolve,evolve,← mul_assoc,← mul_assoc,((h.smul_right t).exp_right).eq]
  simp only [mul_assoc]

lemma evo_comm' (h : Commute U G) (Y : A) (t : ℝ) :
    evolve G Y t * U = evolve G (Y * U) t := by
  rw [evolve,evolve,mul_assoc,← ((h.neg_right.smul_right t).exp_right).eq]
  simp only [mul_assoc]

lemma step_bound {f f' : ℝ → A} {C : ℝ} (h : ∀ s, HasDerivAt f (f' s) s)
    (hc : Continuous f') (ht : 0 ≤ t) (hd : ∀ s ∈ Icc 0 t, ‖f' s‖ ≤ C) :
    ‖f t - f 0‖ ≤ C * t := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      (hc.intervalIntegrable 0 t)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t) (f:=f') (C:=C) (by
      rw [uIoc_of_le ht]
      exact fun s hs => hd s ⟨hs.1.le,hs.2⟩)
  simpa [abs_of_nonneg ht] using hb

/-- Duhamel comparison with an arbitrary time-independent intertwiner. -/
lemma exp_intertwine (hg : star G = -G) (hf : star F = -F)
    (X : A) (ht : 0 ≤ t) :
    ‖X * NormedSpace.exp (t • G) - NormedSpace.exp (t • F) * X‖ ≤ ‖X*G-F*X‖ * t := by
  let f := fun s : ℝ => NormedSpace.exp (s • (-F)) * X * NormedSpace.exp (s • G)
  let d := fun s : ℝ => NormedSpace.exp (s • (-F)) * (X*G-F*X) * NormedSpace.exp (s • G)
  have h (s : ℝ) : HasDerivAt f (d s) s := by
    have hi := ((hasDerivAt_exp_smul_const (-F) s).mul_const X).fun_mul
      (hasDerivAt_exp_smul_const' G s)
    convert hi using 1
    unfold d
    noncomm_ring
  have hneg : star (-F) = -(-F) := by rw [star_neg,hf]
  have hn := step_bound h (by
    let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    unfold d; fun_prop) ht (C:=‖X*G-F*X‖) (fun s _ => by
      rw [show d s = _ from rfl,uright (unitary_t hg s),uleft (unitary_t hneg s)])
  have hs : NormedSpace.exp (t • (-F)) = star (NormedSpace.exp (t • F)) := by
    rw [NormedSpace.star_exp,star_smul,star_trivial,hf]
  rw [← uleft (unitary_t hneg t) (_ - _),mul_sub,
    hs,scancel (unitary_t hf t)]
  simpa only [f,hs,zero_smul,NormedSpace.exp_zero,one_mul,mul_one,mul_assoc] using hn

lemma rot_intertwine (hx : star X = X) (hy : star Y = Y) (U : A) (ht : 0 ≤ t) :
    ‖U * rot X t - rot Y t * U‖ ≤ ‖U*X-Y*U‖ * t := by
  have h := exp_intertwine (iskew hx) (iskew hy) U ht
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,Complex.norm_I,one_mul] at h
  exact h

lemma rot_bound (hx : star X = X) (hy : star Y = Y) (ht : 0 ≤ t) :
    ‖rot X t - rot Y t‖ ≤ ‖X-Y‖ * t := by
  simpa using rot_intertwine hx hy 1 ht

end Holsm
