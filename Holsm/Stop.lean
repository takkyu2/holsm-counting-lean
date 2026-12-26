module

public import Holsm.Lifted
public import Holsm.WallTerms

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

structure Stop (J : ℝ) where
  g : ℝ → ℂ
  C : ℝ
  pos : 0 < C
  le : ∀ z, ‖g z‖ ≤ 1
  one : ∀ z ∈ Icc 0 (3*J), g z = 1
  zero : ∀ z, 4*J < z → g z = 0
  est : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {H : Op E} {L : ℝ} (h : IsSelfAdjoint H) (φ : Op E →⋆ₐ[ℂ] Op F) (K : Op F), 0 < L →
    ‖bracket (φ (diag h (fun z => g (z/L)))) K‖ ≤ C * (‖bracket (φ H) K‖/L)

variable {J : ℝ}

lemma Stop.exists (hj : 0 < J) : Nonempty (Stop J) := by
  let b : ContDiffBump (0:ℝ) := ⟨3*J,4*J,by positivity,by linarith⟩
  let g (t : ℝ) := (b t : ℂ)
  have hs : smoothFilter g := ⟨b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp),
    Complex.ofRealCLM.contDiff.comp b.contDiff⟩
  obtain ⟨C,hc,hf⟩ := hs.linear
  refine ⟨⟨g,C,hc,?_,?_,?_,?_⟩⟩
  · intro z
    rw [show g z = (b z:ℂ) by rfl,Complex.norm_real,Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  · intro z hz
    have he : b z = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]; exact hz.2)
    simp [g,he]
  · intro z hz
    have he : b z = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]; exact hz.le.trans (le_abs_self z))
    simp [g,he]
  intro E _ _ _ F _ _ _ H L h φ K hl
  let U := (commL K).comp φ.toAlgHom.toLinearMap
  change ‖U (diag h _)‖ ≤ _
  simp only [diag,map_sum,map_smul]
  apply hf (fun i => ev h i/L) _ (by positivity)
  intro t
  have he : ∑ i, phase (ev h i/L) t • U (line h i) =
      bracket (rot (φ H) (t/L)) K := by
    have ht (a : ℝ) : phase (a/L) t = phase a (t/L) := by
      simp only [phase,show a/L*t = a*(t/L) by ring]
    simp only [ht,← map_smul,← map_sum]
    change U (diag h (fun z => phase z (t/L))) = _
    rw [diag_osc,← phi_rot]
    rfl
  rw [he]
  refine (bracket_rot (h.map φ) _ _).trans_eq ?_
  rw [abs_div,abs_of_pos hl]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {H A Q P : Op E} {K W Z : Op F} {φ : Op E →⋆ₐ[ℂ] Op F} {v : E} {x : F}

def Stop.op (a : Stop J) (h : IsSelfAdjoint H) (L : ℝ) :=
  diag h (fun z => a.g (z/L))

lemma Stop.norm (a : Stop J) (h : IsSelfAdjoint H) (L : ℝ) : ‖a.op h L‖ ≤ 1 :=
  diag_bound h zero_le_one fun _ => a.le _

lemma Stop.range (a : Stop J) (h : PositiveH H) {L : ℝ} (hl : 0 < L) (v : E) :
    a.op h.1 L v ∈ levels H (Icc 0 (4*J*L)) := by
  apply diag_map
  intro i hi
  exact a.zero _ ((lt_div_iff₀ hl).mpr (lt_of_not_ge fun hh => hi ⟨h.nonneg i,hh⟩))

lemma Stop.high (a : Stop J) (φ : Op E →⋆ₐ[ℂ] Op F) (h : PositiveH H)
    {L : ℝ} (hl : 0 < L) (x : F) :
    3*J*L*‖x-φ (a.op h.1 L) x‖^2 ≤ energy (φ H) (x-φ (a.op h.1 L) x) := by
  have he : x-φ (a.op h.1 L) x = φ (diag h.1 (fun z => 1-a.g (z/L))) x := by
    rw [diag_sub,diag_const,one_smul,map_sub,map_one,sub_apply,one_apply_eq_self]
    rfl
  rw [he]
  apply lifted_high
  intro i hi
  rw [a.one _ ⟨div_nonneg (h.nonneg i) hl.le, (div_le_iff₀ hl).mpr hi.le⟩,sub_self]

end Holsm
