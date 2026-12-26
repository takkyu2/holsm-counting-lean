module

public import Holsm.Fast
public import Holsm.Spectral
public import Holsm.Evolution

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open FourierTransform

namespace Holsm

variable {f : ℝ → ℂ}

lemma smoothFilter.linear (hf : smoothFilter f) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      {ι : Type} [Fintype ι] (x : ι → ℝ) (v : ι → V) {M : ℝ}, 0 ≤ M →
      (∀ t : ℝ, ‖∑ i, phase (x i) t • v i‖ ≤ M * |t|) →
      ‖∑ i, f (x i) • v i‖ ≤ C*M := by
  let h := hf.1.toSchwartzMap hf.2
  let g := 𝓕 h
  let D (t : ℝ) := ‖t‖ * ‖g t‖
  have hi : Integrable D volume := by simpa [D] using g.integrable_pow_mul volume 1
  have hp : 0 ≤ ∫ t, D t := integral_nonneg fun t => by unfold D; positivity
  refine ⟨2*Real.pi*(∫ t, D t)+1,by positivity,?_⟩
  intro V _ _ _ ι _ x v M hm hu
  let F (i : ι) (t : ℝ) := (phase (x i) (2*Real.pi*t) * g t) • v i
  have hi' (i : ι) : Integrable (F i) volume := by
    refine (g.integrable.norm.mul_const ‖v i‖).mono' (by unfold F phase; fun_prop) ?_
    exact Filter.Eventually.of_forall fun t => by simp [F,norm_smul,phase_norm]
  have he : ∑ i, f (x i) • v i = ∫ t : ℝ, ∑ i, F i t := by
    rw [integral_finsetSum _ fun i _ => hi' i]
    refine Finset.sum_congr rfl fun i _ => ?_
    change h (x i) • v i = _
    rw [← inv_schwartz h (x i)]
    exact (integral_smul_const _ _).symm
  rw [he]
  have hb (t : ℝ) : ‖∑ i, F i t‖ ≤ D t * (2*Real.pi*M) := by
    simp only [F,mul_comm _ (g _),mul_smul,← Finset.smul_sum,norm_smul]
    refine (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)).trans_eq ?_
    unfold D
    rw [abs_mul,abs_of_pos (show 0 < 2*Real.pi by positivity),Real.norm_eq_abs]
    ring
  refine (norm_integral_le_of_norm_le (hi.mul_const (2*Real.pi*M))
    (Filter.Eventually.of_forall hb)).trans ?_
  rw [integral_mul_const]; linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H K A B U : Op E} {x y : E} {e d r a b : ℝ}

lemma bracket_rot (h : IsSelfAdjoint H) (X : Op E) (t : ℝ) :
    ‖bracket (rot H t) X‖ ≤ ‖bracket H X‖ * |t| := by
  rcases le_total 0 t with ht|ht
  · rw [bracket_flip,bracket_flip H,abs_of_nonneg ht]
    exact rot_intertwine h.star_eq h.star_eq X ht
  · rw [bracket_flip,bracket_flip H,abs_of_nonpos ht]
    have hn := rot_intertwine h.neg.star_eq h.neg.star_eq X (neg_nonneg.mpr ht)
    simpa only [rot_neg,neg_neg,mul_neg,neg_mul,← neg_sub',norm_neg,bracket] using hn

def smoothReal (g : ℝ → ℝ) := smoothFilter (fun t => (g t:ℂ))

def spectralLip (g : ℝ → ℝ) (C : ℝ) :=
  0 < C ∧ ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {Y : Op V} (h : IsSelfAdjoint Y) (X : Op V),
    ‖bracket (diag h (fun t => (g t:ℂ))) X‖ ≤ C * ‖bracket Y X‖

lemma smoothReal.lipschitz {g : ℝ → ℝ} (hg : smoothReal g) : ∃ C, spectralLip g C := by
  obtain ⟨C,hc,hf⟩ := smoothFilter.linear hg
  refine ⟨C,hc,?_⟩
  intro V _ _ _ Y h X
  change ‖commL X (diag h _)‖ ≤ _
  rw [diag,map_sum]
  simp only [map_smul]
  apply hf _ _ (norm_nonneg _)
  intro t
  have ht := bracket_rot h X t
  change ‖commL X (rot Y t)‖ ≤ _ at ht
  rw [← diag_osc h,diag,map_sum] at ht
  simpa only [map_smul] using ht

end Holsm
