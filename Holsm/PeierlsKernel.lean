module

public import Holsm.Longitudinal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

def BM3 (F : ℝ → Plane → ℝ) :=
  ∀ v : Plane, v = axis ∨ v = north → Tendsto (fun r => F r v) (𝓝[>] 0) (𝓝 0)

variable {F : ℝ → Plane → ℝ} {X : UniformTests}

lemma bm4_iff : BM4 F ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
      a*r ≤ F r v ∧ F r v ≤ b*r := by
  constructor
  · intro h
    have bound (v : Plane) (hv : v = axis ∨ v = north) :
        ∃ a b : ℝ, 0 < a ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, a*r ≤ F r v ∧ F r v ≤ b*r := by
      obtain ⟨hl,hu⟩ := h v hv
      obtain ⟨a,ha,ha'⟩ := EReal.exists_between_coe_real hl
      obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real hu
      refine ⟨a,b,EReal.coe_pos.mp ha,?_⟩
      filter_upwards [self_mem_nhdsWithin, eventually_lt_of_lt_liminf ha',
        eventually_lt_of_limsup_lt hb] with r hr h₁ h₂
      exact ⟨((lt_div_iff₀ hr).mp (EReal.coe_lt_coe_iff.mp h₁)).le,
        ((div_lt_iff₀ hr).mp (EReal.coe_lt_coe_iff.mp h₂)).le⟩
    obtain ⟨a,b,ha,h₁⟩ := bound axis (.inl rfl)
    obtain ⟨c,d,hc,h₂⟩ := bound north (.inr rfl)
    refine ⟨min a c,max 1 (max b d),lt_min ha hc,lt_max_of_lt_left zero_lt_one,?_⟩
    filter_upwards [self_mem_nhdsWithin,h₁,h₂] with r hr hr₁ hr₂ v hv
    have hr' : 0 < r := hr
    rcases hv with rfl|rfl
    · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) hr'.le).trans hr₁.1,
        hr₁.2.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hr'.le)⟩
    · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right ..) hr'.le).trans hr₂.1,
        hr₂.2.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hr'.le)⟩
  · rintro ⟨a,b,ha,_,h⟩ v hv
    constructor
    · refine (EReal.coe_pos.mpr ha).trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
      filter_upwards [self_mem_nhdsWithin,h] with r hr hh
      exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hr).mpr (hh v hv).1)
    · refine lt_of_le_of_lt ?_ (EReal.coe_lt_top b)
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin,h] with r hr hh
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hr).mpr (hh v hv).2)

theorem BM4.zero (h : BM4 F) : BM3 F := by
  obtain ⟨a,b,_,_,hh⟩ := bm4_iff.mp h
  intro v hv
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have bound (c : ℝ) : Tendsto (fun r => c*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.const_mul c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (bound a) (bound b)
    (hh.mono fun _ h => (h v hv).1) (hh.mono fun _ h => (h v hv).2)

theorem BM4.optical (h : BM4 F) (lim : uniformResponse X F) : opticalBM X := by
  obtain ⟨a,b,ha,hb,hh⟩ := bm4_iff.mp h
  let K := max a⁻¹ b
  have hk : 0 < K := lt_max_of_lt_right hb
  refine ⟨F,lim,K,hk,?_⟩
  filter_upwards [self_mem_nhdsWithin,hh] with r hr h'
  have hr' : 0 < r := hr
  have hu (v) (hv : v = axis ∨ v = north) : F r v ≤ K*r :=
    (h' v hv).2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr'.le)
  have hl : r/K ≤ a*r := calc
    _ ≤ r/a⁻¹ := div_le_div_of_nonneg_left hr'.le (by positivity) (le_max_left ..)
    _ = _ := by rw [div_inv_eq_mul,mul_comm]
  exact ⟨hl.trans (h' axis (.inl rfl)).1,hu _ (.inl rfl),hu _ (.inr rfl)⟩

theorem BM4.scale (h : BM4 F) {α : ℝ} (ha : 0 < α) :
    BM4 (fun r v => α*F r v) := by
  obtain ⟨a,b,hl,hu,hh⟩ := bm4_iff.mp h
  refine bm4_iff.mpr ⟨α*a,α*b,by positivity,by positivity,?_⟩
  filter_upwards [hh] with r h' v hv
  rw [mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (h' v hv).1 ha.le,mul_le_mul_of_nonneg_left (h' v hv).2 ha.le⟩

end Holsm
