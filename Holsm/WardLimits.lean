module

public import Holsm.UniformValue

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}
variable {J R r T C t u δ : ℝ} {v q : Plane}

lemma relative_limit (h : regularMask S) (hj : 0 < J) (t : ℝ) :
    Tendsto (fun i => relative (S i) J t) atTop (𝓝 (t^3)) := by
  simpa only [relative,mul_zero,add_zero] using ((h J hj).const_mul 2).const_add (t^3)

lemma uniform_costs (h : regularMask S) (hj : 0 < J) (hu : 0 < u)
    (T C r : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      t ∈ Ioc (0:ℝ) 1 ∧ 4*t*J ≤ 1 ∧ 2*t ≤ 1 ∧
      ∀ᶠ i in atTop, 4*stressBound J*relative (S i) J t ≤ t^2*u ∧
        variation J T C r*relative (S i) J t + t^2*binCost J T C r R t ≤ t^2*u := by
  let D := LocalDynamics.totalScale (pad J) T C r
  have hl : Tendsto (fun R : ℝ => D*Real.exp (-4*R)) atTop (𝓝 0) := by
    have hh : Tendsto (fun R : ℝ => -4*R) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp hh).const_mul D
  filter_upwards [hl.eventually (gt_mem_nhds hu)] with R hR
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : Tendsto (fun t : ℝ => 4*t*J) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul 4).mul_const J
  have h₂ : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) := by simpa using ht.const_mul 2
  have h₃ : Tendsto (fun t : ℝ => 4*stressBound J*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul (4*stressBound J)
  have h₄ : Tendsto (fun t : ℝ => variation J T C r*t + binCost J T C r R t)
      (𝓝[>] 0) (𝓝 (D*Real.exp (-4*R))) := by
    simpa only [binCost,D,mul_zero,zero_add] using (ht.const_mul (variation J T C r)).add
      ((h₂.const_mul (2*D)).add_const (D*Real.exp (-4*R)))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,h₁.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (ge_mem_nhds zero_lt_one),h₃.eventually (gt_mem_nhds hu),
    h₄.eventually (gt_mem_nhds hR)] with t ht ht₁ ht₂ ht₃ ht₄
  refine ⟨ht,ht₁,ht₂,?_⟩
  have hb := relative_limit h hj t
  have h₅ : 4*stressBound J*t^3 < t^2*u := by
    linarith only [mul_lt_mul_of_pos_left ht₃ (pow_pos ht.1 2)]
  have h₆ : variation J T C r*t^3 + t^2*binCost J T C r R t < t^2*u := by
    linarith only [mul_lt_mul_of_pos_left ht₄ (pow_pos ht.1 2)]
  exact ((hb.const_mul (4*stressBound J)).eventually (ge_mem_nhds h₅)).and
    (((hb.const_mul (variation J T C r)).add_const (t^2*binCost J T C r R t)).eventually
      (ge_mem_nhds h₆))

lemma relative_readout (m : ∀ i, Observation (S i) (A i) J)
    (w : Tendsto (fun i => breadth (S i).d) atTop atTop)
    {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) (hu : 0 < u) (ht : 0 < t)
    (q : Plane) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ i in atTop, vol (S i).G*f i ≤ (mesh (S i).d q δ).card*t^2*u := by
  have hj := (m 0).atoms.grid.jpos
  have hs : Tendsto (fun i => J / breadth (S i).d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop w
  have hδ := hd.1
  filter_upwards [hs.eventually (ge_mem_nhds hδ),
    h.eventually (ge_mem_nhds (show 0 < δ^2/J*(t^2*u) by positivity))] with i hi hi'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hi' (vol_pos _).le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      ((m i).atoms.grid.dual q δ hi hd.2) (by positivity)))

lemma ward_error_limit (h : nearGround S) (J : ℝ) :
    Tendsto (fun i => wardError (J^2) ‖(S i).K (S i).Ω‖) atTop (𝓝 0) := by
  have hb := h.const_mul (J^2)
  simpa only [wardError,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add] using
    (((hb.const_mul (J^2)).const_mul 3).add (hb.pow 2)).const_mul 2

lemma current_error_limit (m : ∀ i, Observation (S i) (A i) J) (h : nearGround S)
    (T C r : ℝ) : Tendsto (fun i => readingError (pad J) T C r (energy (S i).K (S i).Ω))
      atTop (𝓝 0) := by
  have hb := Observation.cold m h
  unfold readingError
  simpa using (((hb.const_mul (2*(T/r))).sqrt.const_mul ((pad J)^2)).const_mul C).const_mul
    (2*r*(pad J)^2)

end Ward

end Holsm
