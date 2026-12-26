module

public import Holsm.Pressure

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {N : BulkNet} {J T : ℝ}

/-- Thermodynamic lower bounds, with no assumption of convergence.
The extended liminf avoids even an a priori dimension-growth hypothesis. -/
theorem pressure_liminf (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    (b : Thermodynamic N J) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
      (↑(c*T^4) : EReal) ≤ liminf (fun i => (b.gain T i : EReal)) atTop := by
  obtain ⟨c,T₀,hc,ht,h⟩ := b.pressure hb hi
  refine ⟨c,T₀,hc,ht,fun T hT => ?_⟩
  exact le_liminf_of_le (h:= (h T hT).mono fun _ hh => EReal.coe_le_coe hh)

theorem entropy_liminf (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    (b : Thermodynamic N J) :
    ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ u ∈ Ioc (0:ℝ) u₀,
      (↑(c*u^((3:ℝ)/4)) : EReal) ≤ liminf (fun i => (b.entropy u i : EReal)) atTop := by
  obtain ⟨c,u₀,hc,hu,h⟩ := b.microcanonical hb hi
  refine ⟨c,u₀,hc,hu,fun u hU => ?_⟩
  exact le_liminf_of_le (h:= (h u hU).mono fun _ hh => EReal.coe_le_coe hh)

lemma Box.Physical.thermal_pos {b : Box} (p : b.Physical J) (T : ℝ) :
    0 < thermal p.pos.1 T := by
  obtain ⟨v,hv,_⟩ := p.bottom
  have hx : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  apply Finset.sum_pos (fun _ _ => Real.exp_pos _)
  by_contra! he
  have hh := basis_expand p.pos.1 v
  rw [he,Finset.sum_empty] at hh
  exact hx hh.symm

lemma pressure_shift {b : Box} (p : b.Physical J) (E₀ : ℝ) (ht : 0 < T) :
    pressureAt p E₀ T - (-E₀/vol b.G) = Box.pressureGain p T := by
  have he : ∑ i, Real.exp (-(ev p.pos.1 i + E₀)/T) =
      thermal p.pos.1 T * Real.exp (-E₀/T) := by
    rw [thermal,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [pressureAt,he,Real.log_mul (p.thermal_pos T).ne' (Real.exp_ne_zero _),Real.log_exp,
    mul_add,mul_div_cancel₀ _ ht.ne',Box.pressureGain]
  ring

/-- The ordinary limit, when expressed in terms of the *unshifted*
grand-canonical pressures. -/
theorem pressure_limit (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    (b : Thermodynamic N J) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
      ∀ (E₀ : ℕ → ℝ) (P₀ P : ℝ),
        Tendsto (fun i => -E₀ i/vol (b.box i).G) atTop (𝓝 P₀) →
        Tendsto (fun i => pressureAt (b.model i) (E₀ i) T) atTop (𝓝 P) →
        c*T^4 ≤ P-P₀ := by
  obtain ⟨c,T₀,hc,ht,h⟩ := b.pressure hb hi
  refine ⟨c,T₀,hc,ht,?_⟩
  intro T hT E₀ P₀ P h₀ hP
  apply ge_of_tendsto (hP.sub h₀)
  filter_upwards [h T hT] with i hi'
  rw [pressure_shift _ _ hT.1]
  exact hi'

end Holsm
