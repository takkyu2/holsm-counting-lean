module

public import Holsm.Spacetime

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {f g : ℝ → ℂ} {x y : E} {e d r a b : ℝ}

lemma mult_freq (h : IsSelfAdjoint H) (hr : 0 < r) (f : ℝ → ℂ) (A : Op E) :
    bracket H (mult h f r A) = (r:ℂ) • mult h (freq f) r A := by
  apply mult_ext h
  intro i j
  have hh (u : E) : ⟪basisH h i,H u⟫_ℂ = ⟪H (basisH h i),u⟫_ℂ :=
    (h.isSymmetric _ _).symm
  rw [bracket,sub_apply,eval_mul,eval_mul,inner_sub_right,hh,apply_basis,apply_basis,
    inner_smul_left,Complex.conj_ofReal,map_smul,inner_smul_right,
    smul_apply,inner_smul_right,mult_elem h _ _ _ (apply_basis h j) (apply_basis h i),
    mult_elem h _ _ _ (apply_basis h j) (apply_basis h i),freq]
  have hp : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.ofReal_div,Complex.ofReal_sub]
  field_simp

lemma forward_star (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) :
    IsSelfAdjoint (forward h f r A) := by
  change star _ = _
  simp only [forward,bracket,star_sub,star_mul,star_star]

lemma commute_derive (h : IsSelfAdjoint H) (he : bracket H A = (r:ℂ) • B) :
    bracket H (bracket (star A) A) =
      (r:ℂ) • (bracket (star A) B - bracket (star B) A) := by
  have hh : bracket (star A) H = (r:ℂ) • star B := by
    have h1 := congrArg star he
    simpa only [bracket,star_sub,star_mul,star_smul,h.star_eq,Complex.star_def,Complex.conj_ofReal]
      using h1
  rw [smul_sub]
  have hs (t : ℂ) (X Y : Op E) : t • bracket X Y = bracket X (t • Y) := by
    rw [bracket,bracket,smul_sub,smul_mul_assoc,mul_smul_comm]
  have ht (t : ℂ) (X Y : Op E) : t • bracket X Y = bracket (t • X) Y := by
    rw [bracket,bracket,smul_sub,smul_mul_assoc,mul_smul_comm]
  rw [hs,ht (r:ℂ),← he,← hh]
  unfold bracket; noncomm_ring

variable {s : Source} {J C : ℝ}

def watch (m : Realized s J) (r : ℝ) (g : ℝ → ℂ) (p : AddChar s.G ℂ) : Op s.E :=
  forward m.pos.1 g r (four p s.probe)

lemma watch_herm (m : Realized s J) (r : ℝ) (g : ℝ → ℂ) (p : AddChar s.G ℂ) :
    IsSelfAdjoint (watch m r g p) := forward_star ..

lemma watch_deriv (m : Realized s J) (hr : 0 < r)
    (g : ℝ → ℂ) (p : AddChar s.G ℂ) :
    bracket s.K (watch m r g p) =
      (r:ℂ) • (spatial m r g (freq g) p - spatial m r (freq g) g p) := by
  have hh (f g : ℝ → ℂ) : spatial m r f g p =
      bracket (star (mult m.pos.1 f r (four p s.probe))) (mult m.pos.1 g r (four p s.probe)) := by
    rw [← lineMode_eq m,← lineMode_eq m]; rfl
  rw [hh,hh]
  exact commute_derive m.pos.1 (mult_freq _ hr g _)

lemma watch_double (m : Realized s J) (hr : r ∈ Ioc (0:ℝ) 1)
    (hg : fastTime g C) (hg' : fastTime (freq g) C) (p : AddChar s.G ℂ) :
    ‖bracket (watch m r g p) (bracket s.K (watch m r g p))‖ ≤
      (2*r*quad (localCost J C r) J) / side s.G := by
  rw [watch_deriv m hr.1,watch,spatial_forward]
  have he (X Y Z : Op s.E) :
      bracket X ((r:ℂ) • (Y-Z)) = (r:ℂ) • (bracket X Y - bracket X Z) := by
    simp only [bracket,mul_smul_comm,smul_mul_assoc,← smul_sub,mul_sub,sub_mul]
    congr 1; abel
  rw [he,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.1.le]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (spatial_pair m hr hg hg hg hg' p p)
      (spatial_pair m hr hg hg hg' hg p p))) hr.1.le).trans_eq ?_
  ring

end Holsm
