module

public import Holsm.AveragedState
public import Holsm.Boltzmann

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open scoped ComplexOrder

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {D u : ℝ} {X : ℕ → Torus A}

namespace Invariant
variable (ω : Invariant σ)

lemma bound_value {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Site) (Y : Op (Spins σ I)) :
    |(ω.value f Y).re| ≤ ‖Y‖ :=
  (Complex.abs_re_le_norm _).trans (StateNet.contractive (ω.state f) (ω.unit f) Y)

lemma finite_lower (Y : Torus A) (f : Y.p.G ↪ Site) : Y.E₀ ≤ (ω.value f Y.H).re := by
  let l := ω.linearValue f
  have hl (i) : 0 ≤ (l (line Y.herm i)).re := by
    have he := (ω.pos f (line Y.herm i)).2
    rw [line_square] at he
    exact he
  have hu : ∑ i, (l (line Y.herm i)).re = 1 := by
    rw [← Complex.re_sum,← map_sum,line_sum,show l 1 = 1 from ω.unit f,Complex.one_re]
  change Y.E₀ ≤ (l Y.H).re
  calc
    _ = ∑ i, Y.E₀ * (l (line Y.herm i)).re := by rw [← Finset.mul_sum,hu,mul_one]
    _ ≤ ∑ i, ev Y.herm i * (l (line Y.herm i)).re :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Y.bottom_le i) (hl i)
    _ = (l Y.H).re := by
      conv => rhs; rw [← diag_self Y.herm]
      simp only [diag,map_sum,map_smul,Complex.re_sum,smul_eq_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- Periodizing the restriction of an invariant state changes the energy
per cell by at most a constant times the inverse linear size. -/
lemma upper_trial (Y : Torus A) (a : Regular A Y.p J) :
    -Y.pressure 0 ≤ (ω.value (inc A.S) A.h).re + 1288*J*J*(2*‖A.h‖)/side Y.p.G := by
  let u := (ω.value (inc A.S) A.h).re
  let f := cell Y.p 0
  let v := fun i => (ω.value f (Y.interaction i)).re
  let T := cutSites Y.p.cut J
  have hv (i) : v i = (ω.value ((Y.cluster i).trans f) A.h).re :=
    congrArg Complex.re (ω.nest (Y.cluster i) f A.h)
  have hf (i) (hi : i ∉ T) : v i = u := by
    have he : (Y.cluster i).trans f = move (f i) (inc A.S) :=
      Function.Embedding.ext fun z => cell_off Y.p 0 hi (a.size.support z)
    rw [hv,he,ω.same]
  have he : (ω.value f Y.H).re = ∑ i, v i := by
    change (ω.linearValue f (∑ i, Y.interaction i)).re = _
    rw [map_sum,Complex.re_sum]
    rfl
  have hsum : ∑ x, (v x-u) ≤ (1288*J*J*side Y.p.G)*(2*‖A.h‖) := by
    have hz : ∑ x ∈ T, (v x-u) = ∑ x, (v x-u) :=
      Finset.sum_subset (Finset.subset_univ _) fun x _ h => sub_eq_zero.mpr (hf x h)
    rw [← hz]
    refine (Finset.sum_le_card_nsmul _ _ (2*‖A.h‖) ?_).trans ?_
    · intro i _
      have hb := abs_le.mp (ω.bound_value (inc A.S) A.h)
      have hc := abs_le.mp (ω.bound_value ((Y.cluster i).trans f) A.h)
      rw [hv]
      unfold u
      linarith
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (cut_size a.shape Y.p.nearest a.size.pos.le)
        (by positivity)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← he] at hsum
  have hl := ω.finite_lower Y f
  rw [Torus.pressure,ite_eq_left rfl,neg_div,neg_neg,div_le_iff₀ (vol_pos _)]
  have hz : 1288*J*J*(2*‖A.h‖)/side Y.p.G * vol Y.p.G =
      (1288*J*J*side Y.p.G)*(2*‖A.h‖) := by
    rw [← side_sq]
    have hi := side_pos Y.p.G
    field_simp
  rw [add_mul,hz]
  change (ω.value f Y.H).re - vol Y.p.G*u ≤ _ at hsum
  change Y.E₀ ≤ u*vol Y.p.G + _
  linarith

lemma density_lower (hx : Growing X D)
    (hu : Tendsto (fun i => (X i).pressure 0) atTop (𝓝 u)) :
    -u ≤ (ω.value (inc A.S) A.h).re := by
  obtain ⟨J,hd,h⟩ := bounds_exist A D
  have ht : Tendsto (fun i => 1288*J*J*(2*‖A.h‖)/side (X i).p.G) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hx.size
  simpa only [add_zero] using le_of_tendsto_of_tendsto hu.neg
    (tendsto_const_nhds.add ht) ((hx.regular h hd).mono fun i hi => ω.upper_trial (X i) hi)

end Invariant

end Spin

end Holsm
