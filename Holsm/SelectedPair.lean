module

public import Holsm.Bright
public import Holsm.Pair

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H Q P B A : Op E} {r C T ε t : ℝ}
variable {α S M : ℝ}

def evoL (H : Op E) (t : ℝ) : Op E →ₗ[ℂ] Op E where
  toFun A := evolve (Complex.I • H) A t
  map_add' A B := by simp only [evolve,mul_add,add_mul]
  map_smul' c A := by simp [evolve]

lemma drive_small (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1) :
    ‖((α*Real.sqrt r:ℝ):ℂ)‖ ≤ 1 := by
  have hp := ha.1
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ha.2).trans (Real.sqrt_le_one.mpr hr.2)

lemma drive_action (h : IsSelfAdjoint H) (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (hj : timeBound jet T C 0) (ht : |t| ≤ S) (hm : 0 ≤ M)
    (hb : ∀ u : ℝ, |u| ≤ (S+T)/r → ‖bracket (evolve (Complex.I • H) Q u) B‖ ≤ M) :
    ‖bracket (evolve (Complex.I • H) (drive h r α Q) (t/r)) B‖ ≤ C*M := by
  let L := (commL B).comp (evoL H (t/r))
  change ‖L (((α*Real.sqrt r:ℝ):ℂ) • mult h jet r Q)‖ ≤ C*M
  rw [map_smul,norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (drive_small hr ha)).trans ?_
  apply hj.actionLocal _ _ _ _ hm
  intro u hu
  change ‖bracket (evolve _ (evolve _ _ _) _) B‖ ≤ M
  rw [evo_add,← add_div]
  apply hb
  rw [abs_div,abs_of_pos hr.1]
  exact (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add ht hu)) hr.1.le)

lemma drive_pair (h : IsSelfAdjoint H) (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (hc : 0 < C) (hj : timeBound jet T C 0) (hm : 0 ≤ M)
    (hb : ∀ u : ℝ, |u| ≤ (S+T)/r → ∀ v : ℝ, |v| ≤ (S+T)/r →
      ‖bracket (evolve (Complex.I • H) Q u) (evolve (Complex.I • H) P v)‖ ≤ M)
    (ht : |t| ≤ S) {s : ℝ} (hs : |s| ≤ S) :
    ‖bracket (evolve (Complex.I • H) (drive h r α Q) (t/r))
      (evolve (Complex.I • H) (drive h r α P) (s/r))‖ ≤ C^2*M := by
  rw [sq,mul_assoc]
  apply drive_action h hr ha hj ht (by positivity)
  intro u hu
  rw [bracket_flip]
  apply drive_action h hr ha hj hs hm
  intro v hv
  rw [bracket_flip]
  exact hb u hu v hv

lemma selected_pair (h : IsSelfAdjoint H) (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (w : Band ε) (hq : IsSelfAdjoint Q) (hp : IsSelfAdjoint P)
    (hc : 0 < C) (hj : timeBound jet T C 0) (hs : 0 ≤ S) (hm : 0 ≤ M)
    (hb : ∀ u : ℝ, |u| ≤ (S+T)/r → ∀ v : ℝ, |v| ≤ (S+T)/r →
      ‖bracket (evolve (Complex.I • H) Q u) (evolve (Complex.I • H) P v)‖ ≤ M) :
    ‖bracket (selectedBand h r α w Q) (star (selectedBand h r α w P))‖ ≤
      w.C^2*(C^2*M) + w.C^2/(1+S)^16 * 24 := by
  have hq' := clip_cap h r α hq
  have hp' := (clip_cap h r α hp).star_cap
  have he (t : ℝ) (ht : |t| ≤ S) (s : ℝ) (hu : |s| ≤ S) :
      ‖bracket (evolve (Complex.I • H) (clipped h r α Q) (t/r))
        (evolve (Complex.I • H) (star (clipped h r α P)) (s/r))‖ ≤ C^2*M := by
    refine ((hq'.evolve_cap h (t/r)).pair (hp'.evolve_cap h (s/r))).trans ?_
    rw [drive_skew h r α hp]
    simpa only [bracket,evolve,mul_neg,neg_mul,← neg_sub',norm_neg] using
      drive_pair h hr ha hc hj hm hb ht hu
  rw [selectedBand,selectedBand,mult_star]
  refine (multi_pair h r w.fast w.fast.flip hs (by positivity) he).trans ?_
  have hx : 6 * ‖clipped h r α Q‖ * ‖star (clipped h r α P)‖ ≤ 6*2*2 := by
    gcongr
    · exact hq'.norm
    · exact hp'.norm
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.trans_eq (by norm_num)) (by positivity))

end Holsm
