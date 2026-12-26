module

public import Holsm.SpinOrbit
public import Holsm.TorusShell
public import Holsm.SpinCount

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open ContinuousLinearMap

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {J M : ℝ}

namespace Reference

variable (b : Reference A)

abbrev crystal : Crystal ι where
  G := b.p.G
  E := b.X.space b.N
  q := b.p.q
  l := b.p.line
  τ := b.X.T b.N
  h := b.X.localTerm b.N
  B := b.X.orbital b.N
  K := b.K
  Ω := b.Ω
  k := b.k

lemma positive : PositiveH b.K := by
  refine ⟨?_,b.lower⟩
  change star _ = _
  simp only [K,Torus.sectorH,star_sub,← slice_star,b.X.herm.star_eq,star_smul,Complex.star_def,
    Complex.conj_ofReal,star_one]

lemma model (a : Room A b.p J) : b.crystal.Local (2*J) := by
  have hj := a.size.one
  refine ⟨b.p.shortest,a.space.mono (by linarith),b.positive,b.unit,b.X.translation b.N,?_,?_,
    b.X.homogeneous a b.N,b.X.covariance b.N,b.phase,b.X.term_herm b.N,b.X.orbital_herm b.N,
    fun i => (b.X.term_bound b.N a i).trans (by linarith),
    fun k j => (b.X.orbital_bound b.N a k j).trans (by linarith),b.X.disjoint b.N a,
    fun k i j h => b.X.off b.N a k i j (lt_of_le_of_lt (by linarith : J ≤ 2*J) h),b.X.orbital_comm b.N,b.X.orbital_rot b.N⟩
  · refine ⟨-b.base,?_⟩
    change b.K = bulk (b.X.localTerm b.N) + _
    rw [K,b.X.H_eq,Complex.ofReal_neg,neg_smul,sub_eq_add_neg]
  · refine ⟨b.N,?_⟩
    have he := b.X.Q_eq b.N
    simp only [← Complex.coe_smul,Complex.ofReal_intCast,totalQ,Torus.charge] at he
    rw [Finset.sum_comm] at he
    exact he

lemma eigen (z : b.p.G) :
    U σ z (b.Ω:Spins σ b.p.G) = b.k z • (b.Ω:Spins σ b.p.G) := by
  rw [← action (b.X.Q_shift z)]
  exact congrArg Subtype.val (b.phase z)

lemma shifted (I : Type) [Fintype I] [DecidableEq I] (z : b.p.G)
    (f : I ↪ b.p.G) (Y : Op (Spins σ I)) :
    ⟪(b.Ω:Spins σ b.p.G),onSites σ (shiftBy z f) Y b.Ω⟫_ℂ =
      ⟪(b.Ω:Spins σ b.p.G),onSites σ f Y b.Ω⟫_ℂ := by
  let x : Spins σ b.p.G := b.Ω
  have hu := (rep σ b.p.G).unit z
  have hh := shift_onSites z f Y
  have he : ⟪x,onSites σ f Y x⟫_ℂ = ⟪U σ z x,U σ z (onSites σ f Y x)⟫_ℂ := by
    rw [← adjoint_inner_right,← star_eq_adjoint,← eval_mul,hu.1,one_apply_eq_self]
  have hx : U σ z x = b.k z • x := b.eigen z
  rw [← eval_mul,hh,eval_mul,hx,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
    ← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,
    one_mul] at he
  exact he.symm

end Reference

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Ordinary local convergence at the origin. Growing periods make
each placement z ↦ q z injective on every fixed S eventually. -/
def localLimit (b : ℕ → Reference A) (r : Representation σ F) : Prop :=
  ∀ S : Finset Site, ∀ Y : Op (Spins σ ↥S), ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
    ∀ f : ↥S ↪ (b i).p.G, (∀ z, f z = (b i).p.q z) →
      ‖⟪((b i).Ω:Spins σ (b i).p.G),onSites σ f Y (b i).Ω⟫_ℂ -
        ⟪r.v,r.π (inc S) Y r.v⟫_ℂ‖ ≤ ε

end Spin

end Holsm
