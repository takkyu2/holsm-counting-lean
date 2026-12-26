module

public import Holsm.DensityLower

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open Module ContinuousLinearMap

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {D u : ℝ} {X : ℕ → Torus A}

lemma Growing.unfolded (hx : Growing X D) : growing (fun i => (X i).p.q) := by
  intro R
  filter_upwards [hx.shape,(hx.size.atTop_div_const hx.pos).eventually
    (eventually_ge_atTop R)] with i hi hR
  exact hi.mono hR

namespace Torus

variable (Y : Torus A)

lemma choose_bottom [Nonempty σ] :
    ∃ y : Spins σ Y.p.G, ‖y‖ = 1 ∧ Y.H y = (Y.E₀:ℂ) • y := by
  have hd : 0 < finrank ℂ (Spins σ Y.p.G) := by
    rw [dimension]
    exact pow_pos Fintype.card_pos _
  have : Nonempty (Idx (Spins σ Y.p.G)) := ⟨⟨0,hd⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (ev Y.herm) Finset.univ_nonempty
  have he : Y.E₀ = ev Y.herm i :=
    IsLeast.csInf_eq ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (Finset.mem_univ _)⟩
  exact ⟨basisH Y.herm i,(basisH Y.herm).orthonormal.norm_eq_one _,by rw [he,apply_basis]⟩

lemma average_energy {y : Spins σ Y.p.G} (hy : ‖y‖ = 1) (he : Y.H y = (Y.E₀:ℂ) • y) :
    (Averaged.sample Y.p y (inc A.S) A.h).re = -Y.pressure 0 := by
  have hi : Averaged.flat Y.p (inc A.S) :=
    fun i j h => Subtype.ext (Y.distinct i.property j.property h)
  have hsum : ∑ x, ⟪y,onSites σ (Averaged.put Y.p (inc A.S) hi x) A.h y⟫_ℂ =
      (Y.E₀:ℂ) := by
    change ∑ x, ⟪y,Y.interaction x y⟫_ℂ = _
    rw [← inner_sum,← sum_apply]
    change ⟪y,Y.H y⟫_ℂ = _
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hy]
    simp
  rw [Averaged.sample,dite_eq_left hi,hsum,← Complex.ofReal_mul,Complex.ofReal_re,
    Torus.pressure,ite_eq_left rfl,neg_div,neg_neg,div_eq_inv_mul]

end Torus

/-- Translate-average the bottom eigenvectors before taking a cluster
point. This produces a minimizer independently of the optical test. -/
theorem Growing.least_energy [Nonempty σ] (hx : Growing X D)
    (hu : Tendsto (fun i => (X i).pressure 0) atTop (𝓝 u)) :
    IsLeast (Set.range (fun ω : Invariant σ => (ω.value (inc A.S) A.h).re)) (-u) := by
  choose y hy he using fun i => (X i).choose_bottom
  let s : Averaged.Family σ := ⟨fun i => (X i).p,y,hy,hx.unfolded⟩
  refine ⟨⟨s.state,?_⟩,?_⟩
  · have ht := (Complex.continuous_re.tendsto _).comp (s.converges (inc A.S) A.h)
    exact tendsto_nhds_unique ht ((hu.neg.mono_left (Ultrafilter.of_le atTop)).congr'
      (Eventually.of_forall fun i => ((X i).average_energy (hy i) (he i)).symm))
  · rintro _ ⟨ω,rfl⟩
    exact ω.density_lower hx hu

/-- Unconditional zero-temperature variational identity for the very
same pressure and the very same class of states used in the count. -/
theorem variational_limit [Nonempty σ] (A : Model σ ι) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      IsLeast (Set.range (fun ω : Invariant σ => (ω.value (inc A.S) A.h).re)) (-P 0) := by
  obtain ⟨P,hP⟩ := equilibrium A
  obtain ⟨D,X,hx⟩ := regular_sequence A
  exact ⟨P,hP,hx.least_energy (hP D X hx 0 le_rfl)⟩

end Spin

end Holsm
