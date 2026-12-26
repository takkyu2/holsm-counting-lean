module

public import Holsm.Thermal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {N : BulkNet} {J d e s A r₀ u a c B u₀ : ℝ}

lemma ManyStates.pressure (h : ManyStates N J d e s A r₀) :
    ∃ c D T₀ : ℝ, 0 < c ∧ 0 < D ∧ 0 < T₀ ∧
    ∀ (b : Box) (p : b.Physical J), b.Fits N J →
      ∀ T ∈ Ioc (0:ℝ) T₀, D ≤ side b.G*T^4 → c*T^4 ≤ Box.pressureGain p T := by
  obtain ⟨hd,hde,hs,hA,hr₀,h⟩ := h
  have he := hd.trans hde
  have hr := hr₀.1
  let y := s/(2*e)
  have hy : 0 < y := by unfold y; positivity
  refine ⟨s/2*y^3,A/y^4,r₀/y,by positivity,by positivity,by positivity,?_⟩
  intro b p g T hT hL
  have ht := hT.1
  have hv := vol_pos b.G
  have hl : A ≤ side b.G*(y*T)^4 := by
    rw [div_le_iff₀ (by positivity)] at hL
    exact hL.trans_eq (by ring)
  obtain ⟨q,hq⟩ := h b p g (y*T) ⟨by positivity,(le_div_iff₀' hy).mp hT.2⟩ hl
  refine le_trans ?_ (Box.pressure_lower p ht hq)
  rw [le_div_iff₀ hv]
  have hh : 2*e*y = s := by unfold y; field_simp
  exact le_of_eq (by linear_combination vol b.G*T^4*y^3/2*hh)

theorem pressure_finite (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    {J : ℝ} (hj : 0 < J) :
    ∃ c D T₀ : ℝ, 0 < c ∧ 0 < D ∧ 0 < T₀ ∧
    ∀ (b : Box) (p : b.Physical J), b.Fits N J →
      ∀ T ∈ Ioc (0:ℝ) T₀, D ≤ side b.G*T^4 → c*T^4 ≤ Box.pressureGain p T := by
  obtain ⟨_,_,_,_,_,h⟩ := extensive_count N hb hi hj
  exact h.pressure

structure Thermodynamic (N : BulkNet) (J : ℝ) where
  box : ℕ → Box
  model : ∀ i, (box i).Physical J
  fits : ∀ᶠ i in atTop, (box i).Fits N J
  large : Tendsto (fun i => side (box i).G) atTop atTop

namespace Thermodynamic

def gain (b : Thermodynamic N J) (T : ℝ) (i : ℕ) := Box.pressureGain (b.model i) T
def entropy (b : Thermodynamic N J) (u : ℝ) (i : ℕ) := (b.box i).entropy u

lemma eventually_large (b : Thermodynamic N J) (hu : 0 < u) (D : ℝ) :
    ∀ᶠ i in atTop, D ≤ side (b.box i).G * u :=
  (b.large.eventually (eventually_ge_atTop (D/u))).mono fun _ h => (div_le_iff₀ hu).mp h

lemma pressure (b : Thermodynamic N J) (hb : N.Bottom) (hi : N.Interior) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧
      ∀ T ∈ Ioc (0:ℝ) T₀, ∀ᶠ i in atTop, c*T^4 ≤ b.gain T i := by
  obtain ⟨c,D,T₀,hc,_,ht,h⟩ := pressure_finite N hb hi (b.model 0).jpos
  refine ⟨c,T₀,hc,ht,?_⟩
  intro T hT
  filter_upwards [b.fits,b.eventually_large (pow_pos hT.1 4) D] with i h₁ h₂
  exact h _ (b.model i) h₁ T hT h₂

lemma microcanonical (b : Thermodynamic N J) (hb : N.Bottom) (hi : N.Interior) :
    ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
      ∀ u ∈ Ioc (0:ℝ) u₀, ∀ᶠ i in atTop, c*u^((3:ℝ)/4) ≤ b.entropy u i := by
  obtain ⟨_,_,_,_,_,h⟩ := extensive_count N hb hi (b.model 0).jpos
  have aux {a c D u₀} (hd : DenseStates N J a c D u₀) :
      ∀ u ∈ Ioc (0:ℝ) u₀, ∀ᶠ i in atTop, c*u^((3:ℝ)/4) ≤ b.entropy u i := by
    obtain ⟨ha,_,_,_,hz⟩ := hd
    intro u hu
    have hp := hu.1
    have ha' := ha.1
    filter_upwards [b.fits,b.eventually_large hp D] with i hf hL
    obtain ⟨q,hq⟩ := hz _ (b.model i) hf u hu hL
    have hv := vol_pos (b.box i).G
    refine le_trans ?_ (Box.entropy_lower (by positivity) hq)
    rw [le_div_iff₀ hv]
    exact le_of_eq (by ring)
  exact ⟨_,_,h.density.2.1,h.density.2.2.2.1,aux h.density⟩

end Thermodynamic

end Holsm
