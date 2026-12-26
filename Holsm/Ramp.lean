module

public import Holsm.System

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

lemma rot_scalar {A : Type*} [CStarAlgebra A] (x t : ℝ) :
    rot (x • (1:A)) t = Complex.exp (↑(t*x) * Complex.I) • (1:A) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have he : Continuous (algebraMap ℂ A) := (algebraMapCLM ℂ A).continuous
  rw [Complex.exp_eq_exp_ℂ,← Algebra.algebraMap_eq_smul_one (A:=A) (NormedSpace.exp (↑(t*x) * Complex.I)),
    NormedSpace.map_exp (algebraMap ℂ A) he,Algebra.algebraMap_eq_smul_one,rot]
  rw [smul_comm Complex.I,smul_smul,← algebraMap_smul ℂ (t*x)]
  rw [mul_smul]
  rfl

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {τ h n : G → Op E} {J L : ℝ} {N : ℤ} {nb : G → Finset G}
  {p : AddChar G ℂ} {s : G → ℝ} {z : G}
variable {u : ℝ}

def seamQ (n : G → Op E) (s : G → ℝ) (u : ℝ) := onSet n (fun i => edge u (s i))

lemma ramp_shift (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s) (hL : 0 < L)
    (z : G) :
    τ z * ramp n L s =
      (ramp n L s + seamQ n s (s z) + (-(s z/L)*N) • 1) * τ z := by
  classical
  rw [mul_smul,← a.total,ramp,seamQ,onSet,Finset.smul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addLeft z)
  intro i
  change τ z * ((s i/L) • n i) = (((s (z+i)/L) • n (z+i) +
    if edge (s z) (s (z+i)) then n (z+i) else 0) + -(s z/L) • n (z+i)) * τ z
  rw [mul_smul_comm,a.covQ,← smul_mul_assoc]
  have hi := w.box i
  rcases w.wrap z i with hi'|hi'
  · have ht : ¬edge (s z) (s (z+i)) := by unfold edge; linarith [hi.1]
    rw [ite_eq_right ht,add_zero,← add_smul,hi',show
      (s i+s z)/L + -(s z/L) = s i/L by ring]
  · have ht : edge (s z) (s (z+i)) := by unfold edge; linarith [hi.2]
    rw [ite_eq_left ht,show (s (z+i)/L) • n (z+i) + n (z+i) =
      (s (z+i)/L+1) • n (z+i) by rw [add_smul,one_smul],← add_smul,hi',show
      (s i+s z-L)/L+1 + -(s z/L) = s i/L by field_simp;ring]

def phaseFactor (N : ℤ) (L u t : ℝ) :=
  Complex.exp (↑(t * (-(u/L) * N)) * Complex.I)

lemma factor_norm (N : ℤ) (L u t : ℝ) : ‖phaseFactor N L u t‖ = 1 := by
  simp [phaseFactor,Complex.norm_exp]

lemma ramp_exp (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s)
    (hL : 0 < L) (z : G) (t : ℝ) :
    τ z * rot (ramp n L s) t = phaseFactor N L (s z) t •
      (rot (ramp n L s) t * rot (seamQ n s (s z)) t * τ z) := by
  rw [rot_cov (ramp_shift a w hL z),rot_add ((Commute.one_right _).smul_right _),
    seamQ,rot_add (a.ramp_comm L s _),rot_scalar,mul_smul_comm,mul_one,smul_mul_assoc]
  rfl

lemma ramp_endpoint (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s)
    (hL : 0 < L) (z : G) :
    τ z * rot (ramp n L s) (-(2*Real.pi)) =
      (N • p) z • (rot (ramp n L s) (-(2*Real.pi)) * τ z) := by
  have he : phaseFactor N L (s z) (-(2*Real.pi)) = (N • p) z := by
    rw [phaseFactor,AddChar.zsmul_apply,w.phase,← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hh : rot (seamQ n s (s z)) (-(2*Real.pi)) = 1 := by
    rw [seamQ,← rot_star (onSet_star a.hermQ _),a.q_integer,star_one]
  rw [ramp_exp a w hL,he,hh,mul_one]

end Holsm
