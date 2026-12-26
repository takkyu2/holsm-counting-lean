module

public import Mathlib

/-!
# Momentum orbits, open energy shells and pressure in two dimensions

The public definitions of the counting problems. The tensor model starts
at Spins. The same text occurs at the start of the standalone challenge.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

section
variable {A : Type*} [CStarAlgebra A]

/-- Real-time rotation with a self-adjoint generator. -/
def rot (X : A) (t : ℝ) := NormedSpace.exp (t • (Complex.I • X))
/-- Operator commutator in the stated order. -/
def bracket {A : Type*} [CStarAlgebra A] (X Y : A) := X * Y - Y * X
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E}

def energy (H : Op E) (x : E) := (⟪x, H x⟫_ℂ).re
/-- Range of the spectral projector, with no choice of vectors inside
a degenerate eigenspace. -/
def levels (H : Op E) (I : Set ℝ) : Submodule ℂ E :=
  Submodule.span ℂ {x | ∃ e ∈ I, H x = (e:ℂ) • x}
def PositiveH (H : Op E) : Prop := IsSelfAdjoint H ∧ ∀ x, 0 ≤ energy H x
abbrev Idx (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Fin (finrank ℂ E)
def basisH (h : IsSelfAdjoint H) : OrthonormalBasis (Idx E) ℂ E :=
  h.isSymmetric.eigenvectorBasis rfl
def ev (h : IsSelfAdjoint H) : Idx E → ℝ := h.isSymmetric.eigenvalues rfl
def band (H : Op E) (W : Submodule ℂ E) (e f : ℝ) := levels H (Icc e f) ⊓ W

/-- Translation representation on one fixed-charge sector. -/
structure Translations (T : G → Op E) : Prop where
  unit : ∀ z, T z ∈ unitary (Op E)
  zero : T 0 = 1
  add : ∀ z w, T (z+w) = T z * T w
def fiber (T : G → Op E) (P : Op E) (k : AddChar G ℂ) : Submodule ℂ E where
  carrier := {x | P x = x ∧ ∀ z, T z x = k z • x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨by rw [map_add,h,g],fun z => by rw [map_add,h',g',smul_add]⟩
  smul_mem' := by
    rintro a x ⟨h,h'⟩
    exact ⟨by rw [map_smul,h],fun z => by rw [map_smul,h',smul_comm]⟩

end

/-! ## The lattice and its characters -/

abbrev Plane := ℝ × ℝ
def axis : Plane := (1,0)
def north : Plane := (0,1)
def phase (x t : ℝ) : ℂ := Complex.exp ((↑(x*t):ℂ) * Complex.I)
def vol (G : Type) [Fintype G] : ℝ := Fintype.card G
def side (G : Type) [Fintype G] : ℝ := Real.sqrt (vol G)
def pairing (u v : Plane) : ℝ := u.1*v.1 + u.2*v.2
abbrev Site := ℤ × ℤ
def xy (z : Site) : Plane := (z.1,z.2)
def disp {G : Type} (l : G → Site) (x : G) := xy (l x)

section
variable {G : Type} [AddCommGroup G] [Fintype G]

structure Shortest (q : Site →+ G) (l : G → Site) : Prop where
  section' : ∀ x, q (l x) = x
  short : ∀ u, ‖disp l (q u)‖ ≤ ‖xy u‖
def NoWrap (q : Site →+ G) (R : ℝ) : Prop :=
  ∀ u, q u = 0 → u ≠ 0 → R ≤ ‖xy u‖
def growing {G : ℕ → Type} [∀ i, AddCommGroup (G i)] (q : ∀ i, Site →+ G i) :=
  ∀ R : ℝ, ∀ᶠ i in atTop, NoWrap (q i) R
def sep (d : G → Plane) (x y : G) := ‖d (x-y)‖
def matchesAt (d : G → Plane) (p : AddChar G ℂ) (u : Plane) :=
  ∀ x, p x = phase (pairing u (d x)) 1

open Classical in
def patch (d : G → Plane) (x : G) (r : ℝ) := Finset.univ.filter fun y => sep d x y ≤ r

open Classical in
def mesh (d : G → Plane) (q : Plane) (r : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter fun p => ∃ u, matchesAt d p u ∧ ‖u-q‖ ≤ r
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def bulk (h : G → Op E) := ∑ i, h i
def totalQ (n : G → Op E) := ∑ i, n i

end

/-! ## Rank-free momentum orbit law below a spectral cut -/

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {G : Type} [AddCommGroup G] [Fintype G]

def momentum (T : G → Op E) (k : AddChar G ℂ) := fiber T 1 k
def inWindow (H : Op E) (T : G → Op E) (k : AddChar G ℂ) (I : Set ℝ) :=
  levels H I ⊓ momentum T k
def countAt (H : Op E) (T : G → Op E) (k : AddChar G ℂ) (I : Set ℝ) :=
  finrank ℂ (inWindow H T k I)
/-- No eigenvalue in the open gap above b. The spectrum on either side
may include arbitrary degeneracy. -/
def vacant (H : Op E) (b g : ℝ) := ∀ (x : E), x ≠ 0 →
  ∀ t : ℝ, H x = (t:ℂ) • x → t ≤ b ∨ b+g ≤ t

end

section
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def imageN (G : Type) [AddCommGroup G] (N : ℤ) : AddSubgroup G :=
  (N • AddMonoidHom.id G).range
def orbitSize (G : Type) [AddCommGroup G] [Fintype G] (N : ℤ) :=
  Nat.card (imageN (AddChar G ℂ) N)
/-- The consequences also hold for the difference of two initial intervals. -/
def OrbitLaw (H : Op E) (T : G → Op E) (N : ℤ) (I : Set ℝ) :=
  (∀ k p, countAt H T k I = countAt H T (k+N • p) I) ∧
  orbitSize G N ∣ finrank ℂ (levels H I) ∧
  (Int.gcd N (Fintype.card G) = 1 → ∀ k l, countAt H T k I = countAt H T l I)

end

/-- A fixed-charge torus, directly on a quotient of the integer lattice.
Locality is expressed only as exact commutation at disjoint supports.
Norm bounds, ranges and the inverse relative shortest period can always
be bounded above by the same number M. -/
structure FixedTorus {G E : Type} [AddCommGroup G] [Fintype G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (q : Site →+ G) (τ h n : G → Op E)
    (N : ℤ) (M : ℝ) : Prop where
  surj : Function.Surjective q
  shape : NoWrap q (side G/M)
  translations : Translations τ
  homogeneous : ∀ z i, τ z * h i = h (z+i) * τ z
  covariant : ∀ z i, τ z * n i = n (z+i) * τ z
  herm : ∀ i, star (h i) = h i
  charge : ∀ i, star (n i) = n i
  bound : ∀ i, ‖h i‖ ≤ M
  amount : ∀ i, ‖n i‖ ≤ M
  localComm : ∀ i j, (∀ z, q z = i-j → M < ‖xy z‖) →
    Commute (h i) (h j) ∧ Commute (h i) (n j)
  abelian : ∀ i j, Commute (n i) (n j)
  integer : ∀ i, rot (n i) (2*Real.pi) = 1
  fixed : totalQ n = (N:ℝ) • 1

/-! ## Uniform Peierls response at positive imaginary frequency -/

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E}

def line (h : IsSelfAdjoint H) (i : Idx E) : Op E :=
  InnerProductSpace.rankOne ℂ (basisH h i) (basisH h i)
def gapAt (h : IsSelfAdjoint H) (r : ℝ) (k : Idx E × Idx E) : ℝ :=
  (ev h k.1 - ev h k.2) / r
def mult (h : IsSelfAdjoint H) (f : ℝ → ℂ) (r : ℝ) (A : Op E) : Op E :=
  ∑ k : Idx E × Idx E, f (gapAt h r k) • (line h k.1 * A * line h k.2)
def kernel (z : ℝ) : ℝ := z / (1+z^2)

namespace Ward

abbrev Coeff (G ι : Type) := G → G → ι → ℂ
def dipole {G ι : Type} [AddCommGroup G] (d : G → Plane) (ρ : ι → Plane) (v : Plane) :
    Coeff G ι := fun i k a => ((-pairing v (d (k-i) + ρ a):ℝ):ℂ)*Complex.I
def spread {G E ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (d : G → Plane) (J : ℝ) (B : ι → G → Op E) (c : Coeff G ι) (i : G) :=
  ∑ k ∈ patch d i J, ∑ a, c i k a • B a k
def diamag (H A : Op E) := bracket (star A) (bracket H A)

end Ward
end

section
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E}

def localCorr (h : IsSelfAdjoint H) (F : ℝ → ℝ) (r : ℝ) (A : G → Op E) (i j : G) :=
  (r:ℂ) • bracket (star (A i)) (mult h (fun z => (F z:ℂ)) r (A j))
def wave (p v w : Plane) (z : ℂ) :=
  Complex.exp (((pairing p w : ℂ) + z * (pairing v w : ℂ)) * Complex.I)
def waves (d : G → Plane) (a : G → G → ℂ) (p v : Plane) (z : ℂ) : ℂ :=
  (vol G:ℂ)⁻¹ * ∑ i, ∑ j, wave p v (d (i-j)) z * a i j
def actual (d : G → Plane) (a : G → G → ℂ) (p : Plane) : ℝ :=
  (waves d a p 0 0).re

end

abbrev UniformTests := ℝ → ℝ → Plane → ℕ → ℝ

/-- Dynamic response at zero momentum. At each fixed imaginary frequency,
the thermodynamic limit precedes removal of the spatial cutoff R. -/
def uniformResponse (X : UniformTests) (F : ℝ → Plane → ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
    ∀ ε > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ᶠ i in atTop, |X R r v i - F r v| ≤ ε

/-- Only one positive axial slope and the two upper bounds are needed. -/
def opticalBM (X : UniformTests) : Prop :=
  ∃ F, uniformResponse X F ∧ ∃ K > (0:ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
    r/K ≤ F r axis ∧ F r axis ≤ K*r ∧ F r north ≤ K*r

namespace Ward
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type} [Fintype ι]

open Classical in
def fragmentOf (d : G → Plane) (h : G → Op E) (j : G) (R : ℝ) :=
  ∑ k, if k ∈ patch d j R then h k else 0

lemma fragment_herm (d : G → Plane) {h : G → Op E} (hh : ∀ j, star (h j) = h j)
    (j : G) (R : ℝ) : IsSelfAdjoint (fragmentOf d h j R) := by
  classical
  change star _ = _
  simp [fragmentOf,star_sum,hh]

open Classical in
/-- Local Peierls polarization. The mask restricts the electric field,
not the Hamiltonian that evolves the current. -/
def polarization (d : G → Plane) (B : ι → G → Op E) (D : Finset G) (J : ℝ)
    (ρ : ι → Plane) (v : Plane) :=
  spread d J (fun a k => if k ∈ D then B a k else 0) (dipole d ρ v)

/-- Uniform diamagnetic contact minus the retarded current commutator at
positive imaginary frequency. The multiplier is z/(1+z²) at z=ad(H)/r. -/
def kubo (d : G → Plane) (h : G → Op E) (hh : ∀ j, star (h j) = h j)
    (B : ι → G → Op E) (D : Finset G) (J : ℝ) (ρ : ι → Plane) (ω : Op E → ℂ)
    (R r : ℝ) (v : Plane) : ℝ :=
  let X := polarization d B D J ρ v
  let A := fun i => bracket (h i) (X i)
  let L := fun i j => if sep d i j ≤ R then
    ω (localCorr (fragment_herm d hh j R) kernel r A i j) else 0
  (∑ i, (ω (diamag (h i) (X i))).re) / vol G - actual d L 0 / r^2

end Ward

/-! ## Open energy shells from a low-energy reference vector -/

/-- A periodic system on an arbitrary finite quotient of ℤ². E is a
single charge sector. K has the chosen zero of energy, τ has eigenphase
exp(+ik·x). Orbital positions are held fixed along the sequence. -/
structure Crystal (ι : Type) where
  G : Type
  [group : AddCommGroup G]
  [count : Fintype G]
  E : Type
  [space : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [finit : FiniteDimensional ℂ E]
  q : Site →+ G
  l : G → Site
  τ : G → Op E
  h : G → Op E
  B : ι → G → Op E
  K : Op E
  Ω : E
  k : AddChar G ℂ

attribute [instance] Crystal.group Crystal.count Crystal.space Crystal.inner Crystal.finit

namespace Crystal
variable {ι : Type} [Fintype ι]

def d (b : Crystal ι) := disp b.l
structure Local (b : Crystal ι) (J : ℝ) : Prop where
  shortest : Shortest b.q b.l
  periods : NoWrap b.q 3
  pos : PositiveH b.K
  unit : ‖b.Ω‖ = 1
  rep : Translations b.τ
  ham : ∃ c : ℝ, b.K = bulk b.h + (c:ℂ) • 1
  fixed : ∃ n : ℤ, ∑ a, totalQ (b.B a) = (n:ℂ) • 1
  trans : ∀ z i, b.τ z * b.h i = b.h (z+i) * b.τ z
  cov : ∀ a z i, b.τ z * b.B a i = b.B a (z+i) * b.τ z
  ref : ∀ z, b.τ z b.Ω = b.k z • b.Ω
  herm : ∀ i, star (b.h i) = b.h i
  charge : ∀ a i, star (b.B a i) = b.B a i
  bound : ∀ i, ‖b.h i‖ ≤ J
  amount : ∀ a i, ‖b.B a i‖ ≤ J
  disjoint : ∀ i j, J < sep b.d i j → Commute (b.h i) (b.h j)
  off : ∀ a i j, J < sep b.d i j → Commute (b.h i) (b.B a j)
  abelian : ∀ a b' i j, Commute (b.B a i) (b.B b' j)
  integer : ∀ a i, rot (b.B a i) (2*Real.pi) = 1

end Crystal

section
variable {ι : Type} [Fintype ι] {J : ℝ} {B : ℕ → Crystal ι}

def torusTests (m : ∀ i, (B i).Local J) (ρ : ι → Plane) : UniformTests :=
  fun R r v i => Ward.kubo (B i).d (B i).h (m i).herm (B i).B Finset.univ J ρ
    (fun X => ⟪(B i).Ω,X (B i).Ω⟫_ℂ) R r v

end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The charge eigenspace in the physical Hilbert space. -/
def sector (Q : Op E) (N : ℤ) := Module.End.eigenspace Q.toLinearMap (N:ℂ)

variable {H : Op E}

/-- Thermal trace for the given Hamiltonian, including all multiplicities. -/
def thermal (h : IsSelfAdjoint H) (T : ℝ) := ∑ i, Real.exp (-ev h i/T)

end

/-- The response includes the contact term. Extended reals keep the
statement meaningful even before boundedness of the ratio is known. -/
def BM4 (F : ℝ → Plane → ℝ) :=
  ∀ v : Plane, v = axis ∨ v = north →
    0 < liminf (fun r => (↑(F r v / r) : EReal)) (𝓝[>] 0) ∧
    limsup (fun r => (↑(F r v / r) : EReal)) (𝓝[>] 0) < ⊤

def squareZ (R : ℝ) := (Finset.Icc (-⌊R⌋) ⌊R⌋) ×ˢ (Finset.Icc (-⌊R⌋) ⌊R⌋)

open Classical

/-! A finite set I carries a tensor power with basis the functions I → σ.
Extending a local matrix acts by the identity on the complementary sites. -/

abbrev Spins (σ I : Type) := EuclideanSpace ℂ (I → σ)

namespace Spin

section
variable {I J K σ : Type} {f : I ↪ J} {x y z : J → σ}

def spectators (f : I ↪ J) (x y : J → σ) := ∀ j ∉ Set.range f, x j = y j

lemma spectators.refl (f : I ↪ J) (x : J → σ) : spectators f x x := fun _ _ => rfl

lemma spectators.symm (a : spectators f x y) : spectators f y x := fun j h => (a j h).symm

lemma spectators.trans (a : spectators f x y) (b : spectators f y z) :
    spectators f x z := fun j h => (a j h).trans (b j h)

lemma spectators.eq (a : spectators f x y) (h : x ∘ f = y ∘ f) : x = y := by
  ext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    exact congrFun h i
  exact a j hj

def splice (f : I ↪ J) (x : J → σ) (u : I → σ) := Function.extend f u x

lemma inside (f : I ↪ J) (x : J → σ) (u : I → σ) :
    splice f x u ∘ f = u := funext fun i => f.injective.extend_apply u x i

lemma outside (f : I ↪ J) (x : J → σ) (u : I → σ) :
    spectators f (splice f x u) x := fun j h => Function.extend_apply' u x j h

lemma splice_inj (f : I ↪ J) (x : J → σ) : Function.Injective (splice f x) :=
  Function.LeftInverse.injective (g:=fun y => y ∘ f) (inside f x)

lemma spliced (a : spectators f x y) : splice f x (y ∘ f) = y :=
  ((outside f x (y ∘ f)).trans a).eq (inside f x (y ∘ f))

def amplify (f : I ↪ J) (A : Matrix (I → σ) (I → σ) ℂ) : Matrix (J → σ) (J → σ) ℂ :=
  Matrix.of fun x y => if spectators f x y then A (x ∘ f) (y ∘ f) else 0

lemma entry (f : I ↪ J) (A : Matrix (I → σ) (I → σ) ℂ) (x y : J → σ) :
    amplify f A x y = if spectators f x y then A (x ∘ f) (y ∘ f) else 0 := rfl

variable [Fintype I] [Fintype J] [Fintype σ] [DecidableEq I] [DecidableEq J]

lemma row_expand (f : I ↪ J) (A : Matrix (I → σ) (I → σ) ℂ)
    (B : Matrix (J → σ) (J → σ) ℂ) (x y : J → σ) :
    (amplify f A * B) x y = ∑ p, A (x ∘ f) p * B (splice f x p) y := by
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective _ (splice_inj f x) _ _ ?_ ?_
  · intro z hz
    have hm : ¬ spectators f x z := fun h => hz ⟨_,spliced h⟩
    rw [entry,ite_eq_right hm,zero_mul]
  intro p
  rw [entry,ite_eq_left (outside f x p).symm,inside]

lemma amplify_mul (f : I ↪ J) (A B : Matrix (I → σ) (I → σ) ℂ) :
    amplify f (A*B) = amplify f A * amplify f B := by
  ext x y
  rw [row_expand,entry,Matrix.mul_apply]
  split
  · next h =>
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [entry,ite_eq_left ((outside f x p).trans h),inside]
  · next h =>
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [entry,ite_eq_right (fun hh => h ((outside f x p).symm.trans hh)),mul_zero]

variable [DecidableEq σ]

omit [Fintype σ] [DecidableEq I] [DecidableEq J] in
lemma amplify_one (f : I ↪ J) :
    amplify (σ:=σ) f 1 = 1 := by
  ext x y
  rw [entry,Matrix.one_apply,Matrix.one_apply]
  split
  · next h =>
    have ht : x ∘ f = y ∘ f ↔ x = y := ⟨h.eq,fun he => he ▸ rfl⟩
    simp only [ht]
  · next h =>
    rw [ite_eq_right (show x ≠ y from by rintro rfl; exact h (spectators.refl _ _))]

def injection (σ : Type) [Fintype σ] [DecidableEq σ] (f : I ↪ J) :
    Matrix (I → σ) (I → σ) ℂ →⋆ₐ[ℂ] Matrix (J → σ) (J → σ) ℂ where
  toFun := amplify f
  map_mul' := amplify_mul f
  map_one' := amplify_one f
  map_zero' := by ext; simp [entry]
  map_add' A B := by ext; simp [entry]; split <;> simp
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    have hh (A : Matrix (I → σ) (I → σ) ℂ) : amplify f (c • A) = c • amplify f A := by
      ext; simp only [entry,Matrix.smul_apply]; split <;> simp
    rw [hh,amplify_one]
  map_star' A := by
    ext x y
    rw [entry,Matrix.star_apply,Matrix.star_apply,entry]
    simp [show spectators f y x ↔ spectators f x y from ⟨spectators.symm,spectators.symm⟩]
    split <;> simp

end

section
variable {I J K σ : Type} {f : I ↪ J} {g : J ↪ K} {x y : K → σ}
variable [Fintype σ] [DecidableEq σ]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- Canonical action of the smaller tensor-product algebra on a larger box. -/
def onSites (σ : Type) [Fintype σ] [DecidableEq σ] (f : I ↪ J) :
    Op (Spins σ I) →⋆ₐ[ℂ] Op (Spins σ J) :=
  Matrix.toEuclideanCLM.toStarAlgHom.comp
    ((injection σ f).comp Matrix.toEuclideanCLM.symm.toStarAlgHom)

end

def point {I : Type} (i : I) : Unit ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]

/-- One matrix on a finite cluster of sites, translated with the lattice.
The charge law can be checked on this single cluster. The chemical
potential is included in the local term. -/
structure Model (σ ι : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] where
  S : Finset Site
  center : 0 ∈ S
  h : Op (Spins σ ↥S)
  n : ι → Op (Spins σ Unit)
  ρ : ι → Plane
  herm : star h = h
  charge : ∀ a, star (n a) = n a
  integral : ∀ a, rot (n a) (2*Real.pi) = 1
  comm : ∀ a b, Commute (n a) (n b)
  law : Commute h (∑ a, ∑ x : ↥S, onSites σ (point x) (n a))

structure Period where
  G : Type
  [group : AddCommGroup G]
  [count : Fintype G]
  [dec : DecidableEq G]
  q : Site →+ G
  surj : Function.Surjective q

attribute [instance] Period.group Period.count Period.dec

variable {A : Model σ ι}

def atom (A : Model σ ι) (p : Period) (a : ι) (x : p.G) := onSites σ (point x) (A.n a)

/-- Identifying the sites of a single cluster modulo periods is the only
restriction on defining a finite sample. -/
structure Torus (A : Model σ ι) where
  p : Period
  distinct : Set.InjOn p.q ↑A.S

namespace Torus
variable (X : Torus A)

def cluster (i : X.p.G) : ↥A.S ↪ X.p.G where
  toFun s := i+X.p.q s
  inj' := fun s t h => Subtype.ext (X.distinct s.property t.property (add_left_cancel h))

def interaction (i : X.p.G) := onSites σ (X.cluster i) A.h
def H := bulk X.interaction
def Q := ∑ i, totalQ (atom A X.p i)

lemma herm : IsSelfAdjoint X.H := by
  change star _ = _
  rw [H,bulk,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [interaction,← map_star,A.herm]

def E₀ := sInf (Set.range (ev X.herm))
def K := X.H - (X.E₀:ℂ) • 1

/-- Dimension in one actual integer charge eigenspace, with both energy
endpoints included. -/
def count (q : ℤ) (e f : ℝ) : ℝ := finrank ℂ (band X.K (sector X.Q q) e f)

def pressure (T : ℝ) :=
  if T = 0 then -X.E₀/vol X.p.G else T*Real.log (thermal X.herm T)/vol X.p.G

def probability (T : ℝ) (i : Idx (Spins σ X.p.G)) :=
  Real.exp (-ev X.herm i/T)/thermal X.herm T

def gibbs (T : ℝ) :=
  (∑ i, -X.probability T i * Real.log (X.probability T i))/vol X.p.G

def entropy (u : ℝ) :=
  Real.log (finrank ℂ (levels X.K (Icc 0 (u*vol X.p.G))) : ℝ)/vol X.p.G

end Torus

structure Growing (X : ℕ → Torus A) (D : ℝ) : Prop where
  pos : 0 < D
  size : Tendsto (fun i => side (X i).p.G) atTop atTop
  shape : ∀ᶠ i in atTop, NoWrap (X i).p.q (side (X i).p.G/D)

section
variable {σ I G : Type} [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

def pull (z : G) (x : G → σ) (i : G) := x (z+i)

def shiftMatrix (σ : Type) [DecidableEq σ] (z : G) : Matrix (G → σ) (G → σ) ℂ :=
  Matrix.of fun x y => if y = pull z x then 1 else 0

def U (σ : Type) [Fintype σ] [DecidableEq σ] (z : G) : Op (Spins σ G) :=
  Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=G → σ) (shiftMatrix σ z)

end

section
open ContinuousLinearMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
/-- Orthogonal compression, defined on all operators. Multiplication will
only be used when the indicated factor preserves the subspace. -/
def slice (W : Submodule ℂ E) : Op E →ₗ[ℂ] Op W where
  toFun X := W.subtypeL.adjoint.comp (X.comp W.subtypeL)
  map_add' X Y := by ext x; simp
  map_smul' c X := by ext x; simp

end

namespace Torus
variable (X : Torus A)

def joint (q : ℤ) (k : AddChar X.p.G ℂ) (e f : ℝ) : ℝ :=
  finrank ℂ ↥(band X.K (sector X.Q q) e f ⊓ momentum (U σ) k)

abbrev space (N : ℤ) := sector X.Q N

def T (N : ℤ) (z : X.p.G) := slice (X.space N) (U σ z)
def sectorH (N : ℤ) := slice (X.space N) X.H

end Torus

/-- A vector with definite total charge and absolute momentum. The
reference energy can be the sector bottom or the global bottom. -/
structure Reference (A : Model σ ι) where
  X : Torus A
  N : ℤ
  base : ℝ
  Ω : X.space N
  k : AddChar X.p.G ℂ
  unit : ‖Ω‖ = 1
  phase : ∀ z, X.T N z Ω = k z • Ω
  lower : ∀ y, 0 ≤ energy (X.sectorH N - (base:ℂ) • 1) y

namespace Reference
variable (b : Reference A)

abbrev p := b.X.p
def K := b.X.sectorH b.N - (b.base:ℂ) • 1

end Reference

variable {I : Type}

def move (t : Site) (f : I ↪ Site) : I ↪ Site where
  toFun i := t+f i
  inj' := fun _ _ h => f.injective (add_left_cancel h)
abbrev inc (s : Finset Site) : ↥s ↪ Site := Function.Embedding.subtype _

/-- An algebraic state is specified on all finite placements. This definition
does not refer to a Hilbert-space realization. -/
structure Invariant (σ : Type) [Fintype σ] [DecidableEq σ] where
  value : ∀ {I : Type} [Fintype I] [DecidableEq I], (I ↪ Site) → Op (Spins σ I) → ℂ
  unit : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Site), value f 1 = 1
  linear : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Site) X Y (c : ℂ),
    value f (X+c • Y) = value f X + c * value f Y
  pos : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Site) X,
    (value f (star X*X)).im = 0 ∧ 0 ≤ (value f (star X*X)).re
  nest : ∀ {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (e : I ↪ K) (f : K ↪ Site) X, value f (onSites σ e X) = value (e.trans f) X
  same : ∀ {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Site) X t,
    value (move t f) X = value f X

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {H : Op E} {K : Op F} {d : G → Plane} {J : ℝ}
open Ward

/-- Contact at one center minus its current commutator with the currents
in a finite neighborhood. U is the sum of these latter currents. -/
def meter (h : IsSelfAdjoint H) (D U A : Op E) (r : ℝ) :=
  D - (((r^2)⁻¹:ℝ):ℂ) • ((r:ℂ) • bracket (star U) (mult h (fun z => (kernel z:ℂ)) r A))

end

open Ward

def field (A : Model σ ι) (v : Plane) (m : ↥A.S → Prop) :=
  ∑ u : ↥A.S, ∑ a, (((-pairing v (xy u + A.ρ a):ℝ):ℂ)*Complex.I) •
    (if m u then onSites σ (point u) (A.n a) else 0)

def flow (A : Model σ ι) (v : Plane) (m : ↥A.S → Prop) := bracket A.h (field A v m)
def contactAt (A : Model σ ι) (v : Plane) (m : ↥A.S → Prop) := diamag A.h (field A v m)

/-! The infinite-plane optical test is a single finite observable for
each fixed spatial cutoff. Only the original interaction and orbital
charges, their positions, and the chosen state enter it. -/

def centers (R : ℝ) := insert (0:Site) (squareZ R)
def origin (R : ℝ) : ↥(centers R) := ⟨0,Finset.mem_insert_self ..⟩

namespace Model
variable {R : ℝ} (A : Model σ ι)

def window (R : ℝ) := ((centers R) ×ˢ A.S).image (fun z : Site × Site => z.1+z.2)

lemma in_window (i : ↥(centers R)) (s : ↥A.S) : i.val+s.val ∈ A.window R :=
  Finset.mem_image.mpr ⟨(i.val,s.val),Finset.mem_product.mpr ⟨i.property,s.property⟩,rfl⟩

def translate (i : ↥(centers R)) : ↥A.S ↪ ↥(A.window R) where
  toFun s := ⟨i.val+s.val,A.in_window i s⟩
  inj' := fun _ _ h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))

def patchH (R : ℝ) : Op (Spins σ ↥(A.window R)) :=
  ∑ i : ↥(centers R), onSites σ (A.translate i) A.h

lemma patch_herm (R : ℝ) : IsSelfAdjoint (A.patchH R) := by
  change star _ = _
  rw [patchH,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_star,A.herm]

def patchCurrent (m : Finset Site) (v : Plane) (i : ↥(centers R)) :=
  onSites σ (A.translate i) (flow A v (fun s => i.val+s.val ∈ m))

def patchContact (R : ℝ) (m : Finset Site) (v : Plane) :=
  onSites σ (A.translate (origin R)) (contactAt A v (fun s => (origin R).val+s.val ∈ m))

def test (R : ℝ) (m : Finset Site) (s : ℝ) (v : Plane) :=
  meter (A.patch_herm R) (A.patchContact R m v) (∑ i : ↥(centers R), A.patchCurrent m v i)
    (A.patchCurrent m v (origin R)) s

end Model

namespace Invariant

def minimum (ω : Invariant σ) (A : Model σ ι) : Prop :=
  ∀ ν : Invariant σ, (ω.value (inc A.S) A.h).re ≤ (ν.value (inc A.S) A.h).re

def response (ω : Invariant σ) (A : Model σ ι) (R s : ℝ) (v : Plane) :=
  (ω.value (inc (A.window R)) (A.test R (A.window R) s v)).re

def localLimit (ω : Invariant σ) (b : ℕ → Reference A) : Prop :=
  ∀ S : Finset Site, ∀ Y : Op (Spins σ ↥S), ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    ∀ f : ↥S ↪ (b i).p.G, (∀ z, f z = (b i).p.q z) →
      ‖⟪((b i).Ω:Spins σ (b i).p.G),onSites σ f Y (b i).Ω⟫_ℂ - ω.value (inc S) Y‖ ≤ ε

end Invariant

/-- Uniform response per unit cell, contact included. The large-radius
limit is proved to exist below at every positive imaginary frequency
and in every unit direction. -/
def Invariant.optical (ω : Invariant σ) (A : Model σ ι) (s : ℝ) (v : Plane) :=
  limUnder atTop (fun R => ω.response A R s v)

end Spin

end Holsm

namespace Holsm

/-! Each private postulate has exactly the type of one named proof slot.
The independent solution imports no declaration from this file. -/

/-! ## General counting statements and the size of an orbit -/

private axiom spec_torus_orbit (M : ℝ) (hM : 0 < M) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ {G E : Type} [AddCommGroup G] [Fintype G] [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
      {q : Site →+ G} {τ h n : G → Op E} {N : ℤ},
      FixedTorus q τ h n N M → L₀ ≤ side G →
      let g := C * Real.log (side G)/side G
      ∀ b, vacant (bulk h) b g → OrbitLaw (bulk h) τ N (Iic b) ∧
        ∀ a ≤ b, vacant (bulk h) a g → OrbitLaw (bulk h) τ N (Ioc a b)

/-- Rank-free momentum orbit law on all gapped cuts and isolated bands in an abstract fixed-charge torus. -/
theorem torus_orbit (M : ℝ) (hM : 0 < M) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ {G E : Type} [AddCommGroup G] [Fintype G] [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
      {q : Site →+ G} {τ h n : G → Op E} {N : ℤ},
      FixedTorus q τ h n N M → L₀ ≤ side G →
      let g := C * Real.log (side G)/side G
      ∀ b, vacant (bulk h) b g → OrbitLaw (bulk h) τ N (Iic b) ∧
        ∀ a ≤ b, vacant (bulk h) a g → OrbitLaw (bulk h) τ N (Ioc a b) :=
  spec_torus_orbit M hM

section
variable {ι : Type} [Fintype ι] {J : ℝ} {ρ : ι → Plane} {B : ℕ → Crystal ι}

private axiom spec_torus_shell (m : ∀ i, (B i).Local J) (g : growing (fun i => (B i).q))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (B i).Ω ∈ levels (B i).K (Icc 0 (ε i)))
    (hb : opticalBM (torusTests m ρ)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (B i).G ℂ, (k - (B i).k) ∈ mesh (B i).d 0 (c*E) →
      vol (B i).G ^ b ≤
        (countAt (B i).K (B i).τ k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ)

/-- Superpolynomial state count in fixed open energy shells from finite-volume optical bounds with one axial lower slope. -/
theorem torus_shell (m : ∀ i, (B i).Local J) (g : growing (fun i => (B i).q))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (B i).Ω ∈ levels (B i).K (Icc 0 (ε i)))
    (hb : opticalBM (torusTests m ρ)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (B i).G ℂ, (k - (B i).k) ∈ mesh (B i).d 0 (c*E) →
      vol (B i).G ^ b ≤
        (countAt (B i).K (B i).τ k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) :=
  spec_torus_shell m g hu he hb

end

section
variable {G : Type} [AddCommGroup G] [Fintype G] {q : Site →+ G}

private axiom spec_orbit_smith {s t : ℕ} [NeZero s] [NeZero t]
    (e : G ≃+ ZMod s × ZMod t) (N : ℤ) :
    orbitSize G N = (s / s.gcd N.natAbs) * (t / t.gcd N.natAbs)

/-- Size of the momentum orbit in Smith coordinates. -/
theorem orbit_smith {s t : ℕ} [NeZero s] [NeZero t]
    (e : G ≃+ ZMod s × ZMod t) (N : ℤ) :
    orbitSize G N = (s / s.gcd N.natAbs) * (t / t.gcd N.natAbs) :=
  spec_orbit_smith e N

private axiom spec_quotient_factors (hq : Function.Surjective q) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ Nonempty (G ≃+ ZMod s × ZMod t) ∧
      Fintype.card G = s*t ∧
      ∀ N : ℤ, orbitSize G N = (s / s.gcd N.natAbs) * (t / t.gcd N.natAbs)

/-- The factors exist for every finite quotient of the plane lattice. -/
theorem quotient_factors (hq : Function.Surjective q) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ Nonempty (G ≃+ ZMod s × ZMod t) ∧
      Fintype.card G = s*t ∧
      ∀ N : ℤ, orbitSize G N = (s / s.gcd N.natAbs) * (t / t.gcd N.natAbs) :=
  spec_quotient_factors hq

end

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι}

/-! ## Theorems for a translated finite tensor interaction -/

private axiom spec_orbit (A : Model σ ι) {D : ℝ} (hd : 0 < D) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ (X : Torus A) (N : ℤ), NoWrap X.p.q (side X.p.G/D) → L₀ ≤ side X.p.G →
      let g := C * Real.log (side X.p.G)/side X.p.G
      ∀ b, vacant (X.sectorH N) b g → OrbitLaw (X.sectorH N) (X.T N) N (Iic b) ∧
        ∀ a ≤ b, vacant (X.sectorH N) a g → OrbitLaw (X.sectorH N) (X.T N) N (Ioc a b)

/-- Rank-free momentum orbit law on exact charge eigenspaces of a finite-range lattice model, including empty sectors. -/
theorem orbit (A : Model σ ι) {D : ℝ} (hd : 0 < D) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ (X : Torus A) (N : ℤ), NoWrap X.p.q (side X.p.G/D) → L₀ ≤ side X.p.G →
      let g := C * Real.log (side X.p.G)/side X.p.G
      ∀ b, vacant (X.sectorH N) b g → OrbitLaw (X.sectorH N) (X.T N) N (Iic b) ∧
        ∀ a ≤ b, vacant (X.sectorH N) a g → OrbitLaw (X.sectorH N) (X.T N) N (Ioc a b) :=
  spec_orbit A hd

private axiom spec_spacing (A : Model σ ι) {D : ℝ} (hd : 0 < D) :
    ∃ C L₀ : ℝ, 0 < C ∧ 1 < L₀ ∧
    ∀ (X : Torus A) (N : ℤ), NoWrap X.p.q (side X.p.G/D) → L₀ ≤ side X.p.G →
      let H := X.sectorH N
      let g := C * Real.log (side X.p.G)/side X.p.G
      ∀ b : ℝ, let d := finrank ℂ (levels H (Iic b))
      (¬ orbitSize X.p.G N ∣ d → ∃ e ∈ Ioo b (b+g), ∃ x : X.space N, x ≠ 0 ∧ H x = (e:ℂ) • x) ∧
      (0 < d → ∀ h ≥ (0:ℝ), min (orbitSize X.p.G N) (d + ⌊h/g⌋₊) ≤
        finrank ℂ (levels H (Iic (b+h))))

/-- Spectral spacing and counting lower bound from any nonempty cut, including the ground level. -/
theorem spacing (A : Model σ ι) {D : ℝ} (hd : 0 < D) :
    ∃ C L₀ : ℝ, 0 < C ∧ 1 < L₀ ∧
    ∀ (X : Torus A) (N : ℤ), NoWrap X.p.q (side X.p.G/D) → L₀ ≤ side X.p.G →
      let H := X.sectorH N
      let g := C * Real.log (side X.p.G)/side X.p.G
      ∀ b : ℝ, let d := finrank ℂ (levels H (Iic b))
      (¬ orbitSize X.p.G N ∣ d → ∃ e ∈ Ioo b (b+g), ∃ x : X.space N, x ≠ 0 ∧ H x = (e:ℂ) • x) ∧
      (0 < d → ∀ h ≥ (0:ℝ), min (orbitSize X.p.G N) (d + ⌊h/g⌋₊) ≤
        finrank ℂ (levels H (Iic (b+h)))) :=
  spec_spacing A hd

variable {ω : Invariant σ} {D : ℝ} {b : ℕ → Reference A}

private axiom spec_state_response [Nonempty σ] (ω : Invariant σ) (A : Model σ ι) (s : ℝ) (hs : 0 < s)
    (v : Plane) (hv : ‖v‖ = 1) :
    Tendsto (fun R => ω.response A R s v) atTop (𝓝 (ω.optical A s v))

/-- At fixed positive frequency the optical response always exists. -/
theorem state_response [Nonempty σ] (ω : Invariant σ) (A : Model σ ι) (s : ℝ) (hs : 0 < s)
    (v : Plane) (hv : ‖v‖ = 1) :
    Tendsto (fun R => ω.response A R s v) atTop (𝓝 (ω.optical A s v)) :=
  spec_state_response ω A s hs v hv

private axiom spec_state_shell [Nonempty σ] (g : growing (fun i => (b i).p.q))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (b i).Ω ∈ levels (b i).K (Icc 0 (ε i)))
    (ll : ω.localLimit b) (hb : BM4 (ω.optical A)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ d > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (b i).p.G ℂ, ∀ u : Plane, ‖u‖ ≤ c*E →
      (∀ z : Site, (k - (b i).k) ((b i).p.q z) = phase (pairing u (xy z)) 1) →
      vol (b i).p.G ^ d ≤
        (countAt (b i).K ((b i).X.T (b i).N) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ)

/-- Superpolynomial state count in fixed open energy shells from ordinary local convergence to a state satisfying the infrared optical bounds. -/
theorem state_shell [Nonempty σ] (g : growing (fun i => (b i).p.q))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (b i).Ω ∈ levels (b i).K (Icc 0 (ε i)))
    (ll : ω.localLimit b) (hb : BM4 (ω.optical A)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ d > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (b i).p.G ℂ, ∀ u : Plane, ‖u‖ ≤ c*E →
      (∀ z : Site, (k - (b i).k) ((b i).p.q z) = phase (pairing u (xy z)) 1) →
      vol (b i).p.G ^ d ≤
        (countAt (b i).K ((b i).X.T (b i).N) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) :=
  spec_state_shell g hu he ll hb

private axiom spec_state_count [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side X.p.G*u →
        ∃ q : ℤ, c*vol X.p.G*u^((3:ℝ)/4) ≤
          Real.log (X.count q (a*u*vol X.p.G) (u*vol X.p.G))

/-- Extensive logarithmic state count in a single integer charge sector and positive energy-density window. -/
theorem state_count [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side X.p.G*u →
        ∃ q : ℤ, c*vol X.p.G*u^((3:ℝ)/4) ≤
          Real.log (X.count q (a*u*vol X.p.G) (u*vol X.p.G)) :=
  spec_state_count h hb hd

private axiom spec_state_window [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ a c B r₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < r₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ r ∈ Ioc (0:ℝ) r₀, B ≤ side X.p.G*r^4 →
        ∃ (q : ℤ) (k : AddChar X.p.G ℂ),
          c*vol X.p.G*r^3 ≤ Real.log (X.count q (a*r^4*vol X.p.G) (r^4*vol X.p.G)) ∧
          Real.exp (c*vol X.p.G*r^3 - Real.log (vol X.p.G)) ≤
            X.joint q k (a*r^4*vol X.p.G) (r^4*vol X.p.G)

/-- Joint single-charge and single-momentum state count in a positive energy-density window. -/
theorem state_window [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ a c B r₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < r₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ r ∈ Ioc (0:ℝ) r₀, B ≤ side X.p.G*r^4 →
        ∃ (q : ℤ) (k : AddChar X.p.G ℂ),
          c*vol X.p.G*r^3 ≤ Real.log (X.count q (a*r^4*vol X.p.G) (r^4*vol X.p.G)) ∧
          Real.exp (c*vol X.p.G*r^3 - Real.log (vol X.p.G)) ≤
            X.joint q k (a*r^4*vol X.p.G) (r^4*vol X.p.G) :=
  spec_state_window h hb hd

private axiom spec_state_entropy [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ X : ℕ → Torus A, Growing X D → ∀ u ∈ Ioc (0:ℝ) u₀,
      (↑(c*u^((3:ℝ)/4)) : EReal) ≤ liminf (fun i => ((X i).entropy u : EReal)) atTop

/-- Lower bound on the limiting microcanonical entropy density for bounded-shape growing tori. -/
theorem state_entropy [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ ∀ X : ℕ → Torus A, Growing X D → ∀ u ∈ Ioc (0:ℝ) u₀,
      (↑(c*u^((3:ℝ)/4)) : EReal) ≤ liminf (fun i => ((X i).entropy u : EReal)) atTop :=
  spec_state_entropy h hb hd

private axiom spec_state_finite_pressure [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ c B T₀ : ℝ, 0 < c ∧ 0 < B ∧ 0 < T₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ T ∈ Ioc (0:ℝ) T₀, B ≤ side X.p.G*T^4 →
        c*T^4 ≤ X.pressure T - X.pressure 0

/-- Finite-volume low-temperature pressure increment above the zero-temperature pressure. -/
theorem state_finite_pressure [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) (hd : 0 < D) :
    ∃ c B T₀ : ℝ, 0 < c ∧ 0 < B ∧ 0 < T₀ ∧
      ∀ X : Torus A, NoWrap X.p.q (side X.p.G/D) → ∀ T ∈ Ioc (0:ℝ) T₀, B ≤ side X.p.G*T^4 →
        c*T^4 ≤ X.pressure T - X.pressure 0 :=
  spec_state_finite_pressure h hb hd

private axiom spec_equilibrium [Nonempty σ] (A : Model σ ι) :
    ∃ P : ℝ → ℝ, ∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
      Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))

/-- Existence of a common pressure without any optical assumption. -/
theorem equilibrium [Nonempty σ] (A : Model σ ι) :
    ∃ P : ℝ → ℝ, ∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
      Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T)) :=
  spec_equilibrium A

private axiom spec_variational_limit [Nonempty σ] (A : Model σ ι) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      IsLeast (Set.range (fun ω : Invariant σ => (ω.value (inc A.S) A.h).re)) (-P 0)

/-- The minimum energy per cell is attained and equals minus the common pressure at zero. -/
theorem variational_limit [Nonempty σ] (A : Model σ ι) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      IsLeast (Set.range (fun ω : Invariant σ => (ω.value (inc A.S) A.h).re)) (-P 0) :=
  spec_variational_limit A

private axiom spec_state_pressure [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀, c*T^4 ≤ P T-P 0

/-- Common thermodynamic pressure and its quartic low-temperature increment. -/
theorem state_pressure [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀, c*T^4 ≤ P T-P 0 :=
  spec_state_pressure h hb

private axiom spec_state_equilibrium [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      ConvexOn ℝ (Ici (0:ℝ)) P ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
        c*T^4 ≤ P T-P 0 ∧
        c*T^3 ≤ derivWithin P (Iio T) T ∧
        derivWithin P (Iio T) T ≤ derivWithin P (Ioi T) T ∧
        ∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D →
          (↑(c*T^3) : EReal) ≤ liminf (fun i => ((X i).gibbs T : EReal)) atTop

/-- Convexity of the thermodynamic pressure, one-sided entropy slope bounds, and Gibbs entropy density lower bound. -/
theorem state_equilibrium [Nonempty σ] (h : ω.minimum A) (hb : BM4 (ω.optical A)) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      ConvexOn ℝ (Ici (0:ℝ)) P ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
        c*T^4 ≤ P T-P 0 ∧
        c*T^3 ≤ derivWithin P (Iio T) T ∧
        derivWithin P (Iio T) T ≤ derivWithin P (Ioi T) T ∧
        ∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D →
          (↑(c*T^3) : EReal) ≤ liminf (fun i => ((X i).gibbs T : EReal)) atTop :=
  spec_state_equilibrium h hb

end Spin

end Holsm
