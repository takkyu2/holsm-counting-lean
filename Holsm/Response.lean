module

public import Holsm.Spectral
public import Holsm.Pointwise

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}

def sample (h : IsSelfAdjoint H) (F : ℝ → ℝ) (r : ℝ) (A : Op E) (x : E) : ℝ :=
  r * (spect h (A x) (fun t => F (t/r)) - spect h (star A x) (fun t => F (-(t/r))))

def signed (h : IsSelfAdjoint H) (F : ℝ → ℝ) (r : ℝ) (A : Op E) : Op E :=
  (r:ℂ) • bracket (star A) (mult h (fun z => (F z : ℂ)) r A)

def forward (h : IsSelfAdjoint H) (g : ℝ → ℂ) (r : ℝ) (A : Op E) :=
  bracket (star (mult h g r A)) (mult h g r A)

lemma signed_element (h : IsSelfAdjoint H) (F : ℝ → ℝ) (r : ℝ) (A : Op E) (x : E) :
    energy (signed h F r A) x =
      r * ((⟪A x,mult h (fun z => (F z:ℂ)) r A x⟫_ℂ).re -
        (⟪star A x,mult h (fun z => (F (-z):ℂ)) r (star A) x⟫_ℂ).re) := by
  let B := mult h (fun z => (F z:ℂ)) r A
  have he : star B = mult h (fun z => (F (-z):ℂ)) r (star A) := by
    unfold B; rw [mult_star]; simp
  have hx : ⟪x,B (star A x)⟫_ℂ = ⟪star B x,star A x⟫_ℂ := by
    rw [← adjoint_inner_left,← star_eq_adjoint]
  have ha : ⟪x,star A (B x)⟫_ℂ = ⟪A x,B x⟫_ℂ := by
    rw [star_eq_adjoint,adjoint_inner_right]
  have hy : (⟪star B x,star A x⟫_ℂ).re = (⟪star A x,star B x⟫_ℂ).re :=
    inner_re_symm (𝕜:=ℂ) _ _
  change energy ((r:ℂ) • bracket (star A) B) x = _
  rw [energy,smul_apply,inner_smul_right,Complex.re_ofReal_mul,bracket,sub_apply,
    inner_sub_right,Complex.sub_re,eval_mul,eval_mul,ha,hx,hy,he]

lemma forward_elem (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) (x : E) :
    energy (forward h f r A) x = ‖mult h f r A x‖^2 - ‖star (mult h f r A) x‖^2 := by
  let B := mult h f r A
  have hf : (⟪x,star B (B x)⟫_ℂ).re = ‖B x‖^2 := by
    rw [star_eq_adjoint,adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hg : (⟪x,B (star B x)⟫_ℂ).re = ‖star B x‖^2 := by
    rw [star_eq_adjoint,← adjoint_inner_left]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  change energy (bracket (star B) B) x = _
  rw [energy,bracket,sub_apply,eval_mul,eval_mul,inner_sub_right,Complex.sub_re,hf,hg]

lemma signed_zero (h : IsSelfAdjoint H) (F : ℝ → ℝ) (r : ℝ) (A : Op E) (hx : H x = 0) :
    energy (signed h F r A) x = sample h F r A x := by
  have he (f : ℝ → ℝ) (u : E) :
      (⟪u,diag h (fun z => (f z:ℂ)) u⟫_ℂ).re = spect h u f := by
    simpa only [energy,Complex.ofReal_re] using diag_energy h (fun z => (f z:ℂ)) u
  rw [signed_element,diag_mult_zero _ _ _ _ hx,diag_mult_zero _ _ _ _ hx,he,he]
  rfl

lemma forward_le (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) (x : E) :
    energy (forward h f r A) x ≤ ‖mult h f r A x‖^2 := by
  rw [forward_elem]; exact sub_le_self _ (sq_nonneg _)

lemma forward_zero (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) (hx : H x = 0) :
    r * energy (forward h f r A) x = sample h (fun z => ‖f z‖^2) r A x := by
  rw [forward_elem,mult_star,diag_mult_zero _ _ _ _ hx,diag_mult_zero _ _ _ _ hx,
    diag_norm,diag_norm]
  simp only [sample,Complex.norm_conj]

end Holsm
