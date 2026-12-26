module

public import Holsm.Tile
public import Holsm.Gibbs
public import Holsm.OneMomentum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- One state in a fixed ambient representation. The bounded test
operators are formed entirely inside the finite local matrix algebras.
The infrared optical condition concerns that state alone. -/
structure Planar where
  F : Type
  [space : NormedAddCommGroup F]
  [inner : InnerProductSpace ℂ F]
  [complete : CompleteSpace F]
  ι : Type
  [atoms : Fintype ι]
  κ : Type
  [terms : Fintype κ]
  p : ℕ → RegionBlock F ι
  v : F
  ρ : ι → Plane
  w : ι → κ → ℝ
  z : ∀ i, κ → (p i).G
  J : ℝ
  admissible : ∀ i, (p i).Admissible v J
  rule : ∀ i, Stencil (p i).d ρ (z i) w J
  large : Tendsto (fun i => side (p i).G) atTop atTop
  wide : Tendsto (fun i => breadth (p i).d) atTop atTop
  regular : regularMask (fun i => (admissible i).src)
  optical : localBM (planeTests admissible ρ)

attribute [instance] Planar.space Planar.inner Planar.complete Planar.atoms Planar.terms

namespace Planar

variable (P : Planar)

def net := observationNet (fun i => (P.admissible i).observation) P.rule P.large P.wide
  P.regular (plane_bottom P.admissible)
  (plane_bm P.admissible (P.rule 0).atoms P.large P.wide P.optical)

lemma bottom : P.net.Bottom := fun i => (P.admissible i).ground.bottom
lemma interior : P.net.Interior := P.regular

/-- The torus fits by agreement of the *bare* interaction away from a
boundary of length O(L). No target eigenvector or optical response occurs. -/
def compatibleBox (b : Box) (M : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∃ f : b.G → (P.p i).G, Chart b.d (P.p i).d f (b.radius M) ∧
    ∀ x ∈ (P.p i).inside, ∃ φ : Op b.E →⋆ₐ[ℂ] Op (P.p i).E, (P.p i).Tile b M φ ∧
      ∀ j ∈ patch b.d 0 (2*b.radius M),
        φ (b.n j) = weave (P.z i) P.w (P.p i).B (x+f j)

lemma fits {b : Box} {M : ℝ} (h : P.compatibleBox b M) : b.Fits P.net M := by
  filter_upwards [h] with i hi
  obtain ⟨f,hf,hx⟩ := hi
  refine ⟨f,hf,?_⟩
  intro x hy
  let y : (P.p i).G := x
  obtain ⟨φ,ht,hφ⟩ := hx y hy
  let a := (P.p i).action P.v
  refine ⟨a.comp φ,ht.seam (P.admissible i),?_⟩
  intro j hj
  change a (φ (b.n j)) = weave (P.z i) P.w ((P.p i).charges P.v) (y+f j)
  rw [hφ _ hj,weave,weave,map_sum]
  simp only [map_sum,map_smul,RegionBlock.charges,a]

end Planar
open Planar

/-- Extensive finite-size counting from one plane state. This controls sectors of arbitrary
compatible tori uniformly, even if their ground states select a different phase. -/
theorem plane_count (P : Planar) {M : ℝ} (hp : 0 < M) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
    ∀ b : Box, b.Physical M → P.compatibleBox b M → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side b.G*u →
      ∃ q : ℤ, c*vol b.G*u^((3:ℝ)/4) ≤ Real.log (b.sectorCount q (a*u*vol b.G) (u*vol b.G)) := by
  obtain ⟨a,c,B,u₀,ha,hc,hB,hu,h⟩ := sector_log_count P.net P.bottom P.interior hp
  exact ⟨a,c,B,u₀,ha,hc,hB,hu,fun b hb hf => h b hb (P.fits hf)⟩

theorem plane_finite (P : Planar) {M : ℝ} (hp : 0 < M) :
    ∃ c D T₀ : ℝ, 0 < c ∧ 0 < D ∧ 0 < T₀ ∧
    ∀ (b : Box) (p : b.Physical M), P.compatibleBox b M →
      ∀ T ∈ Ioc (0:ℝ) T₀, D ≤ side b.G*T^4 → c*T^4 ≤ Box.pressureGain p T := by
  obtain ⟨c,D,T₀,hc,hD,ht,h⟩ := pressure_finite P.net P.bottom P.interior hp
  exact ⟨c,D,T₀,hc,hD,ht,fun b hb hf => h b hb (P.fits hf)⟩

theorem plane_pressure (P : Planar) {M : ℝ} (b : ℕ → Box)
    (m : ∀ i, (b i).Physical M) (f : ∀ᶠ i in atTop, P.compatibleBox (b i) M)
    (l : Tendsto (fun i => side (b i).G) atTop atTop) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
      (↑(c*T^4) : EReal) ≤ liminf (fun i => (Box.pressureGain (m i) T : EReal)) atTop :=
  pressure_liminf P.net P.bottom P.interior ⟨b,m,f.mono (fun _ h => P.fits h),l⟩

end Holsm
