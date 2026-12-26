module

public import Holsm.Statement

/-!
# Auxiliary geometry, finite Hamiltonians and local comparisons

These structures are used inside the proofs. See Holsm.Statement for
the hypotheses of the microscopic results.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

section
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Effective transverse length. On long rectangles it scales as the
shorter side, not as the square root of the area. -/
def breadth (d : G → Plane) := vol G/(1+‖d‖)
/-- A two-dimensional lattice and its reciprocal grid.
The distance uses a shortest displacement in the maximum norm. -/
structure Grid (d : G → Plane) (J : ℝ) : Prop where
  one : 1 ≤ J
  zero : d 0 = 0
  neg : ∀ x, ‖d (-x)‖ = ‖d x‖
  add : ∀ x y, ‖d (x+y)‖ ≤ ‖d x‖ + ‖d y‖
  east : ∃ x, d x = axis
  north : ∃ x, d x = (0,1)
  zone : ∀ p, ∃ u, matchesAt d p u ∧ ‖u‖ ≤ Real.pi
  upper : ∀ x r, 0 ≤ r → ((patch d x r).card:ℝ) ≤ J*(1+r)^2
  lower : ∀ x r, 1 ≤ r → r ≤ breadth d → r^2/J ≤ ((patch d x r).card:ℝ)
  dual : ∀ q r, J/breadth d ≤ r → r ≤ 1 → vol G * r^2/J ≤ ((mesh d q r).card:ℝ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- All physical terms are microscopic operators. We only need locality
of their commutators, so the definition survives sector restriction. -/
structure Micro (d : G → Plane) (h n : G → Op E) (J : ℝ) : Prop where
  grid : Grid d J
  herm : ∀ i, star (h i) = h i
  charge : ∀ i, star (n i) = n i
  bound : ∀ i, ‖h i‖ ≤ J
  amount : ∀ i, ‖n i‖ ≤ J
  disjoint : ∀ i j, J < sep d i j → Commute (h i) (h j)
  off : ∀ i j, J < sep d i j → Commute (h i) (n j)
  abelian : ∀ i j, Commute (n i) (n j)
  conserve : ∀ i, Commute (h i) (∑ j, n j)
  integer : rot (∑ i, n i) (2*Real.pi) = 1

end
/-! ## Periodic boxes and one ambient ground state -/

/-- A physical target. Grand-canonical terms include their share of the scalar
shift by the actual bottom. There is no choice of thermodynamic phase here. -/
structure Box where
  G : Type
  [group : AddCommGroup G]
  [count : Fintype G]
  E : Type
  [space : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [finit : FiniteDimensional ℂ E]
  d : G → Plane
  h : G → Op E
  n : G → Op E

attribute [instance] Box.group Box.count Box.space Box.inner Box.finit

namespace Box

def H (b : Box) := bulk b.h
def Q (b : Box) := totalQ b.n
def radius (b : Box) (J : ℝ) := side b.G/J
structure Physical (b : Box) (J : ℝ) : Prop where
  micro : Micro b.d b.h b.n J
  regular : b.radius J ≤ breadth b.d
  pos : PositiveH b.H
  bottom : ∃ v : b.E, ‖v‖ = 1 ∧ b.H v = 0

end Box

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def Box.sectorCount (b : Box) (q : ℤ) (e f : ℝ) : ℝ :=
  finrank ℂ (band b.H (sector b.Q q) e f)

namespace Box

def pressureGain {b : Box} {J : ℝ} (p : b.Physical J) (T : ℝ) :=
  T*Real.log (thermal p.pos.1 T)/vol b.G

end Box
variable {J : ℝ}

/-- Unshifted finite pressure. E₀ is the scalar subtracted from the
grand-canonical Hamiltonian when forming the target. -/
def pressureAt {b : Box} (p : b.Physical J) (E₀ T : ℝ) :=
  T*Real.log (∑ i, Real.exp (-(ev p.pos.1 i + E₀)/T))/vol b.G

end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {G' : Type} [AddCommGroup G'] [Fintype G']
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The same lattice on an unwrapped ball of radius 2D. -/
structure Chart (d : G → Plane) (e : G' → Plane) (f : G → G') (D : ℝ) : Prop where
  zero : f 0 = 0
  bij : BijOn f (patch d 0 (2*D)) (patch e 0 (2*D))
  iso : ∀ i ∈ patch d 0 (2*D), ∀ j ∈ patch d 0 (2*D),
    sep e (f i) (f j) = sep d i j
/-- A finite, real charge interpolation preserving the monopole and
both dipole components. It is allowed to have negative weights. -/
structure Stencil (d : G → Plane) (ρ : ι → Plane) (z : κ → G)
    (w : ι → κ → ℝ) (J : ℝ) : Prop where
  one : 1 ≤ J
  atoms : (Fintype.card ι:ℝ) ≤ J
  terms : (Fintype.card κ:ℝ) ≤ J
  place : ∀ a, ‖ρ a‖ ≤ J
  short : ∀ k, ‖d (z k)‖ ≤ J
  bound : ∀ a k, |w a k| ≤ J
  mass : ∀ a, ∑ k, w a k = 1
  first : ∀ a, ∑ k, w a k • d (z k) = ρ a
def weave (z : κ → G) (w : ι → κ → ℝ) (B : ι → G → Op E) (x : G) :=
  ∑ a, ∑ k, (w a k:ℂ) • B a (x-z k)
/-- Microscopic terms before the intracell interpolation. -/
structure Orbitals (d : G → Plane) (h : G → Op E) (B : ι → G → Op E) (J : ℝ) : Prop where
  grid : Grid d J
  herm : ∀ i, star (h i) = h i
  charge : ∀ a i, star (B a i) = B a i
  bound : ∀ i, ‖h i‖ ≤ J
  amount : ∀ a i, ‖B a i‖ ≤ J
  disjoint : ∀ i j, J < sep d i j → Commute (h i) (h j)
  off : ∀ a i j, J < sep d i j → Commute (h i) (B a j)
  abelian : ∀ a b i j, Commute (B a i) (B b j)
  conserve : ∀ i, Commute (h i) (∑ a, totalQ (B a))
  integer : rot (∑ a, totalQ (B a)) (2*Real.pi) = 1

end

namespace Region
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (π : Op E →⋆ₐ[ℂ] Op F) (v : F) (D : Op F)

/-- The local ground-state inequality. D is the finite sum of all
Hamiltonian terms meeting the region (including crossings). -/
def Ground : Prop := ∀ X : Op E, let z := ⟪π X v,bracket D (π X) v⟫_ℂ
  z.im = 0 ∧ 0 ≤ z.re

end Region

/-- The uncompressed microscopic data of one large region of the
plane. π represents its full matrix algebra. H includes only terms
meeting that region. W replaces the periodic wrap by the physical
boundary terms. Everything acts in the same ambient representation. -/
structure RegionBlock (F ι : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  G : Type
  [group : AddCommGroup G]
  [count : Fintype G]
  E : Type
  [space : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [finit : FiniteDimensional ℂ E]
  π : Op E →⋆ₐ[ℂ] Op F
  d : G → Plane
  h : G → Op E
  B : ι → G → Op E
  inside : Finset G
  W : Op F

attribute [instance] RegionBlock.group RegionBlock.count RegionBlock.space RegionBlock.inner RegionBlock.finit

namespace RegionBlock
open Region
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι]

def H (p : RegionBlock F ι) := p.π (bulk p.h) + p.W
def width (p : RegionBlock F ι) (J : ℝ) := max (side p.G) (‖p.d‖/J)/J
structure Admissible (p : RegionBlock F ι) (v : F) (J : ℝ) : Prop where
  atoms : Orbitals p.d p.h p.B J
  unit : ‖v‖ = 1
  ground : Ground p.π v p.H
  herm : star p.W = p.W
  bound : ‖p.W‖ ≤ J*side p.G
  wall : ∀ i ∈ p.inside, ∀ j, sep p.d i j ≤ p.width J + J →
    Commute p.W (p.π (p.h j)) ∧ ∀ a, Commute p.W (p.π (p.B a j))
/-- Regrouping the original interaction into a tile, the exterior, and
the finite list of bonds cut or added at the seam. All equations here
refer to the ambient microscopic operators, before compression. -/
def Tile (p : RegionBlock F ι) (b : Box) (M : ℝ) (φ : Op b.E →⋆ₐ[ℂ] Op p.E) :=
  ∃ (Z : Op F) (n : ℕ) (u : Fin n → Op F),
    p.H = p.π (φ b.H) + Z + ∑ k, u k ∧ (∀ X, Commute Z (p.π (φ X))) ∧
    (∑ k, ‖u k‖) ≤ M*side b.G ∧
    (∀ k, ∃ S : Finset b.G, (S.card:ℝ) ≤ M ∧ ∀ j ∉ S, Commute (u k) (p.π (φ (b.h j)))) ∧
    ∀ k, ∀ j ∈ patch b.d 0 (3*b.radius M),
      Commute (u k) (p.π (φ (b.h j))) ∧ Commute (u k) (p.π (φ (b.n j)))

open Classical in
def rim (b : RegionBlock F ι) (R : ℝ) :=
  Finset.univ.filter fun x => (∃ y ∈ b.inside, sep b.d x y ≤ R) ∧
    x ∉ Finset.univ.filter (fun i => ∀ j, sep b.d i j ≤ R → j ∈ b.inside)

variable {v : F} {J : ℝ} {p : ℕ → RegionBlock F ι}

def uniformTests (m : ∀ i, (p i).Admissible v J) (ρ : ι → Plane) : UniformTests :=
  fun R r u i => Ward.kubo (p i).d (p i).h (m i).atoms.herm (p i).B (p i).inside J ρ
    (fun X => ⟪v,(p i).π X v⟫_ℂ) R r u

end RegionBlock

/-- A single ground state in an ambient Hilbert space. All measurements
below are on its local matrix algebras. The sampled sets have negligible
fixed-width boundaries relative to the enclosing volume. -/
structure Medium where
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
  regular : ∀ R > (0:ℝ), Tendsto (fun i => ((p i).rim R).card / vol (p i).G) atTop (𝓝 0)
  optical : opticalBM (RegionBlock.uniformTests admissible ρ)

attribute [instance] Medium.space Medium.inner Medium.complete Medium.atoms Medium.terms

namespace Medium
variable (P : Medium)

/-- The torus fits by agreement of the *bare* interaction away from a
boundary of length O(L). No target eigenvector or optical response occurs. -/
def compatibleBox (b : Box) (M : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∃ f : b.G → (P.p i).G, Chart b.d (P.p i).d f (b.radius M) ∧
    ∀ x ∈ (P.p i).inside, ∃ φ : Op b.E →⋆ₐ[ℂ] Op (P.p i).E, (P.p i).Tile b M φ ∧
      ∀ j ∈ patch b.d 0 (2*b.radius M),
        φ (b.n j) = weave (P.z i) P.w (P.p i).B (x+f j)

end Medium

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {ι : Type}

/-- Disjoint copies of the full matrix algebra. All statements about
their possible joint spectra are consequences, not hypotheses. -/
def Copies (φ : ι → Op E →⋆ₐ[ℂ] Op F) :=
  ∀ i j, i ≠ j → ∀ X Y, Commute (φ i X) (φ j Y)

end

/-- A disjoint packing by identical tiles. e,f are the scalar bottoms
removed from the two Hamiltonians. The only errors are actual bonds along
the cuts and terms on the uncovered sites. -/
structure Cover (a b : Box) (e f C : ℝ) where
  n : ℕ
  lift : Fin n → Op a.E →⋆ₐ[ℂ] Op b.E
  disjoint : Copies lift
  packed : n * vol a.G ≤ vol b.G
  leftover : vol b.G - n * vol a.G ≤ C * side a.G * side b.G
  m : ℕ
  bonds : Fin m → Op b.E
  bound : ∀ i, ‖bonds i‖ ≤ C
  boundary : (m:ℝ) ≤ C * (n * side a.G + side a.G * side b.G)
  cut : b.H + (f:ℂ) • 1 =
    (∑ i, lift i a.H) + ((n*e:ℝ):ℂ) • 1 + ∑ i, bonds i
/-- Ordinary finite on-site dimension, unshifted term bound and
geometric tilings. No assumed convergence of free energies. -/
structure Tiled (B : ℕ → Box) (E₀ : ℕ → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  large : Tendsto (fun i => side (B i).G) atTop atTop
  sites : ∃ d : ℕ, 0 < d ∧ Real.log d ≤ C ∧
    ∀ i, finrank ℂ (B i).E ≤ d ^ Fintype.card (B i).G
  terms : ∀ i, ∃ g : (B i).G → Op (B i).E,
    (B i).H + (E₀ i:ℂ) • 1 = bulk g ∧ ∀ j, ‖g j‖ ≤ C
  tiling : ∀ᶠ i in atTop, ∀ᶠ j in atTop, Nonempty (Cover (B i) (B j) (E₀ i) (E₀ j) C)

end Holsm
