module

public import Holsm.Uncut

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Uniform approximation in the second scale yields both ordered
limits. There is no common rate of convergence in the first scale. -/
theorem radius_limit {X : ℝ → ℕ → ℝ} {y : ℝ → ℝ} {z : ℕ → ℝ}
    (hx : ∀ R ≥ 0, Tendsto (X R) atTop (𝓝 (y R)))
    (hz : ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ᶠ i in atTop, |z i-X R i| ≤ ε) :
    ∃ L, Tendsto z atTop (𝓝 L) ∧ Tendsto y atTop (𝓝 L) := by
  have hm (ε : ℝ) (he : 0 < ε) : ∀ᶠ R in atTop, ∀ᶠ i in atTop, |z i-y R| ≤ ε := by
    have hp : 0 < ε/2 := by positivity
    filter_upwards [eventually_ge_atTop 0,hz _ hp] with R hr hR
    filter_upwards [hR,Metric.tendsto_nhds.mp (hx R hr) _ hp] with i hi ht
    rw [Real.dist_eq] at ht
    exact (abs_sub_le _ _ _).trans ((add_le_add hi ht.le).trans_eq (by ring))
  have hc : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have hp : 0 < ε/3 := by positivity
    obtain ⟨R,hR⟩ := (hm _ hp).exists
    obtain ⟨n,hn⟩ := eventually_atTop.mp hR
    refine ⟨n,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    have hj' := hn j hj
    rw [abs_sub_comm] at hj'
    exact (abs_sub_le _ (y R) _).trans_lt ((add_le_add (hn i hi) hj').trans_lt (by linarith))
  obtain ⟨L,hl⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L,hl,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [hm (ε/2) (by positivity)] with R hR
  rw [Real.dist_eq,abs_sub_comm]
  exact lt_of_le_of_lt (le_of_tendsto (hl.sub_const (y R)).abs hR) (half_lt_self he)

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane} {v : Plane} {J r : ℝ}

/-- At fixed imaginary frequency the patch and the full periodic Kubo
commutator are uniformly close even in a nonstationary state. -/
theorem entire (hj : 0 < J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s : Source} {B : ι → s.G → Op s.E} (m : Observation s B J),
      (∃ c : ℝ, s.K = bulk s.h + (c:ℂ) • 1) → R*pad J ≤ side s.G →
      |inBox m ρ ‖s.d‖ r v - inBox m ρ R r v| ≤ ε := by
  filter_upwards [LocalDynamics.localized (pad_pos hj) hr
    (show 0 < ε*r^2 by positivity)] with R hx
  intro s B m hm hl
  let M := dynamics m ha (dipole_small m.atoms.grid hρ hv)
  have hh := hx M hm (current_herm m ρ v) hl
  rw [inBox_eq m ha hρ hv,inBox_eq m ha hρ hv,sub_sub_sub_cancel_left,← sub_div,abs_div,
    abs_of_pos (sq_pos_of_pos hr),M.full hm,abs_sub_comm]
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr hh

end Ward

end Holsm
