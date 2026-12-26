module

public import Holsm.Boltzmann
public import Holsm.StateResults

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {ω : Invariant σ}
variable [Nonempty σ] {D : ℝ} {X : ℕ → Torus A} {P : ℝ → ℝ}

lemma Torus.convex (X : Torus A) : ConvexOn ℝ (Ici (0:ℝ)) X.pressure := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici _)
  intro x y z hx hz hxy hyz
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  refine le_trans (b:=X.gibbs y) ((div_le_iff₀ (sub_pos.mpr hxy)).mpr ?_)
    ((le_div_iff₀ (sub_pos.mpr hyz)).mpr ?_)
  · linarith only [X.support hy (show 0 ≤ x from hx)]
  · linarith only [X.support hy (show 0 ≤ z from hz)]

lemma convex_limit (h : ∀ T ≥ 0, Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) :
    ConvexOn ℝ (Ici (0:ℝ)) P := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have ht := (convex_Ici (𝕜:=ℝ) (0:ℝ)) hx hy ha hb hab
  simp only [smul_eq_mul] at ht ⊢
  apply le_of_tendsto_of_tendsto (h _ ht) (((h x hx).const_mul a).add ((h y hy).const_mul b))
  exact Eventually.of_forall fun i => (X i).convex.2 hx hy ha hb hab

/-- Entropy slopes follow from convexity on the closed half-line.
The two derivatives need not agree. -/
lemma pressure_slopes (hp : ConvexOn ℝ (Ici (0:ℝ)) P) {T : ℝ} (ht : 0 < T) :
    HasDerivWithinAt P (derivWithin P (Iio T) T) (Iio T) T ∧
    HasDerivWithinAt P (derivWithin P (Ioi T) T) (Ioi T) T ∧
    (P T-P 0)/T ≤ derivWithin P (Iio T) T ∧
    derivWithin P (Iio T) T ≤ derivWithin P (Ioi T) T := by
  have hi : T ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici,mem_Ioi]
  refine ⟨hp.hasDerivWithinAt_leftDeriv_of_mem_interior hi,
    hp.hasDerivWithinAt_rightDeriv_of_mem_interior hi,?_,
    hp.leftDeriv_le_rightDeriv_of_mem_interior hi⟩
  simpa only [slope_def_field,sub_zero] using hp.slope_le_leftDeriv_of_mem_interior
    (show (0:ℝ) ∈ Ici 0 from le_rfl) hi ht

end Spin

end Holsm
