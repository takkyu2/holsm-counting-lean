module

public import Holsm.KernelMap
public import Holsm.Tiled

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace RegionBlock

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι] {v : F} {J : ℝ} {p : ℕ → RegionBlock F ι}

lemma compressed (m : ∀ i, (p i).Admissible v J) (ρ : ι → Plane) :
    uniformTests m ρ = Ward.electrical (fun i => (m i).observation) ρ := by
  funext R r u i
  exact Ward.kubo_map ((p i).action v) _ _ (m i).atoms.herm (m i).observation.atoms.herm
    (p i).B (p i).inside J ρ _ (fun X => ⟪(m i).src.Ω,X (m i).src.Ω⟫_ℂ)
    (m i).matrix R r u

end RegionBlock

namespace Medium

variable (P : Medium)

lemma densities : localBM (planeTests P.admissible P.ρ) := by
  have hh := P.optical
  rw [RegionBlock.compressed] at hh
  let m := fun i => (P.admissible i).observation
  have hb := Ward.optical_density m (P.rule 0).atoms (P.rule 0).place P.large P.wide
    P.regular (plane_bottom P.admissible) hh
  rw [plane_eq P.admissible (P.rule 0).atoms]
  exact (compatible_readings m (P.rule 0).atoms P.ρ P.large P.wide
    (plane_bottom P.admissible)).bm.mpr hb

def planar : Planar where
  F := P.F
  ι := P.ι
  κ := P.κ
  p := P.p
  v := P.v
  ρ := P.ρ
  w := P.w
  z := P.z
  J := P.J
  admissible := P.admissible
  rule := P.rule
  large := P.large
  wide := P.wide
  regular := P.regular
  optical := P.densities

end Medium

/-- Single-sector extensive log count within the window, independent of all
periodic ground-state selections. -/
theorem uniform_count (P : Medium) {M : ℝ} (hp : 0 < M) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
    ∀ b : Box, b.Physical M → P.compatibleBox b M → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side b.G*u →
      ∃ q : ℤ, c*vol b.G*u^((3:ℝ)/4) ≤ Real.log (b.sectorCount q (a*u*vol b.G) (u*vol b.G)) :=
  plane_count P.planar hp

theorem uniform_finite (P : Medium) {M : ℝ} (hp : 0 < M) :
    ∃ c D T₀ : ℝ, 0 < c ∧ 0 < D ∧ 0 < T₀ ∧
    ∀ (b : Box) (p : b.Physical M), P.compatibleBox b M →
      ∀ T ∈ Ioc (0:ℝ) T₀, D ≤ side b.G*T^4 → c*T^4 ≤ Box.pressureGain p T :=
  plane_finite P.planar hp

theorem uniform_pressure_liminf (P : Medium) {M : ℝ} (b : ℕ → Box)
    (m : ∀ i, (b i).Physical M) (f : ∀ᶠ i in atTop, P.compatibleBox (b i) M)
    (l : Tendsto (fun i => side (b i).G) atTop atTop) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
      (↑(c*T^4) : EReal) ≤ liminf (fun i => (Box.pressureGain (m i) T : EReal)) atTop :=
  plane_pressure P.planar b m f l

theorem uniform_pressure (P : Medium) {B : ℕ → Box} {E₀ : ℕ → ℝ} {J C : ℝ}
    (m : ∀ i, (B i).Physical J)
    (f : ∀ᶠ i in atTop, P.compatibleBox (B i) J) (t : Tiled B E₀ C) :
    ∃ p : ℝ → ℝ,
      Tendsto (fun i => -E₀ i/vol (B i).G) atTop (𝓝 (p 0)) ∧
      (∀ T > 0, Tendsto (fun i => pressureAt (m i) (E₀ i) T) atTop (𝓝 (p T))) ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀, c*T^4 ≤ p T-p 0 :=
  thermodynamic_pressure P.planar m f t

end Holsm
