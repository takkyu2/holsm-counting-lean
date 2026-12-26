module

public import Holsm.Extensive

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {N : BulkNet} {J d e s A r₀ u a c B u₀ : ℝ}

lemma fourth_root (hu : 0 < u) :
    (u ^ ((1:ℝ)/4)) ^ (4:ℕ) = u ∧ (u ^ ((1:ℝ)/4)) ^ (3:ℕ) = u ^ ((3:ℝ)/4) := by
  constructor
  · rw [← Real.rpow_mul_natCast hu.le]
    norm_num
  · rw [← Real.rpow_mul_natCast hu.le]
    norm_num

def DenseStates (N : BulkNet) (J a c B u₀ : ℝ) :=
  a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
  ∀ b : Box, b.Physical J → b.Fits N J → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side b.G*u →
    ∃ q : ℤ, Real.exp (c*vol b.G*u^((3:ℝ)/4)) ≤ b.sectorCount q (a*u*vol b.G) (u*vol b.G)

lemma ManyStates.density (h : ManyStates N J d e s A r₀) :
    DenseStates N J (d/e) (s/e^((3:ℝ)/4)) (A*e) (e*r₀^4) := by
  obtain ⟨hd,hde,hs,hA,hr₀,h⟩ := h
  have he := hd.trans hde
  have h₀ := hr₀.1
  refine ⟨⟨by positivity,(div_lt_one he).mpr hde⟩,by positivity,by positivity,by positivity,?_⟩
  intro b p a u hu hL
  have hp := hu.1
  let r := (u/e)^((1:ℝ)/4)
  have hr : 0 < r := by unfold r; positivity
  have hr4 : r^4 = u/e := (fourth_root (div_pos hp he)).1
  have hr3 : r^3 = u^((3:ℝ)/4)/e^((3:ℝ)/4) := by
    rw [← Real.div_rpow hp.le he.le]
    exact (fourth_root (div_pos hp he)).2
  have hv : r ≤ r₀ := by
    by_contra! h'
    exact (not_lt.mpr ((div_le_iff₀' he).mpr hu.2)) (hr4 ▸ pow_lt_pow_left₀ h' h₀.le
      (by decide : 4 ≠ 0))
  have hl : A ≤ side b.G*r^4 := by rw [hr4,← mul_div_assoc,le_div_iff₀ he]; exact hL
  obtain ⟨q,hq⟩ := h b p a r ⟨hr,hv⟩ hl
  refine ⟨q,?_⟩
  rw [hr4,hr3] at hq
  rwa [show d/e*u*vol b.G = d*vol b.G*(u/e) by ring,
      show u*vol b.G = e*vol b.G*(u/e) by field_simp,
      show s/e^((3:ℝ)/4)*vol b.G*u^((3:ℝ)/4) =
        s*vol b.G*(u^((3:ℝ)/4)/e^((3:ℝ)/4)) by ring]

/-- The single-sector entropy bound. Both the lower and upper endpoints
are positive and of order uV. The sector may depend on the box and u. -/
theorem sector_log_count (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    {J : ℝ} (hj : 0 < J) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
    ∀ b : Box, b.Physical J → b.Fits N J → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side b.G*u →
      ∃ q : ℤ, c*vol b.G*u^((3:ℝ)/4) ≤ Real.log (b.sectorCount q (a*u*vol b.G) (u*vol b.G)) := by
  obtain ⟨d,e,s,A,r₀,h⟩ := extensive_count N hb hi hj
  obtain ⟨ha,hc,hB,hu,hx⟩ := h.density
  refine ⟨_,_,_,_,ha,hc,hB,hu,?_⟩
  intro b p g u h' hL
  obtain ⟨q,hq⟩ := hx b p g u h' hL
  exact ⟨q,(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hq)).mpr hq⟩

end Holsm
