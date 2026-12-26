module

public import Holsm.Force

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Q P B A : Op E} {r C T ε t : ℝ}

def relax (h : IsSelfAdjoint H) (r : ℝ) :=
  diag h (fun z => (((1+z/r)⁻¹:ℝ):ℂ))

lemma relax_star (h : IsSelfAdjoint H) (r : ℝ) : star (relax h r) = relax h r := diag_real ..

lemma relax_bound (h : PositiveH H) (hr : 0 < r) : ‖relax h.1 r‖ ≤ 1 := by
  apply diag_bound h.1 zero_le_one
  intro i
  have hi := h.nonneg i
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

lemma relax_small (h : PositiveH H) (hr : 0 < r) (x : E) :
    energy H (relax h.1 r x) ≤ r*‖x‖^2 := by
  let f (z : ℝ) := (((1+z/r)⁻¹:ℝ):ℂ)
  rw [h_energy h.1,spect,← (basisH h.1).sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [relax,diag_inner,norm_mul,mul_pow,← mul_assoc,id_eq,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hi := h.nonneg i
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hb : ev h.1 i/r ≤ (1+ev h.1 i/r)^2 := by nlinarith [div_nonneg hi hr.le]
  exact (div_le_iff₀' hr).mp hb

lemma relax_force (h : PositiveH H) (hq : IsSelfAdjoint Q) (hr : 0 < r)
    (hb : ‖bracket Q (bracket H Q)‖ ≤ C) :
    ‖relax h.1 r * bracket H Q * relax h.1 r‖ ≤ (1+C)*Real.sqrt r := by
  let G := Complex.I • Q
  have hg : star G = -G := iskew hq.star_eq
  have he : bracket G H = (-Complex.I) • bracket H Q := by
    unfold G bracket
    simp [smul_sub]
    abel
  have hh : ‖bracket G (bracket G H)‖ ≤ C := by
    rw [he]
    have hid (X : Op E) : bracket G ((-Complex.I) • X) = bracket Q X := by
      unfold bracket G
      rw [smul_mul_assoc,mul_smul_comm,← mul_smul,smul_mul_assoc,mul_smul_comm,
        ← mul_smul]
      simp
    rwa [hid]
  have hf := force_bound h hg (Real.sqrt_pos.mpr hr) hh (relax_bound h hr)
    (fun x => by rw [Real.sq_sqrt hr.le]; exact relax_small h hr x)
  rwa [relax_star,he,mul_smul_comm,smul_mul_assoc,norm_smul,norm_neg,
    Complex.norm_I,one_mul] at hf

def soft (z : ℝ) := eta z * eta z

lemma soft_time : finiteTime soft := eta_finite.mul eta_finite

lemma factor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 < r) :
    (r:ℂ) * (((1+x/r)⁻¹:ℝ):ℂ) ^ 2 * jet ((x-y)/r) =
    (soft ((x-y)/r) - (((1+x/r)⁻¹:ℝ):ℂ) * jet ((x-y)/r)) *
      ((((1+x/r)⁻¹:ℝ):ℂ) * (((1+y/r)⁻¹:ℝ):ℂ) * ((x:ℂ)-y)) := by
  have hp : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu : (r:ℂ)+(x:ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < r+x).ne'
  have hv : (r:ℂ)+(y:ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < r+y).ne'
  unfold jet soft
  push_cast
  field_simp
  ring

end Holsm
