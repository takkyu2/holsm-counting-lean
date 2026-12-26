module

public import Holsm.MeshSize
public import Holsm.Growing
public import Holsm.Islands
public import Holsm.Sector

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- Rank-free momentum orbit law on an abstract fixed-charge torus, uniform in the energy threshold, dimension, and N. -/
theorem torus_orbit (M : ℝ) (hM : 0 < M) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ {G E : Type} [AddCommGroup G] [Fintype G] [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
      {q : Site →+ G} {τ h n : G → Op E} {N : ℤ},
      FixedTorus q τ h n N M → L₀ ≤ side G →
      let g := C * Real.log (side G)/side G
      ∀ b, vacant (bulk h) b g → OrbitLaw (bulk h) τ N (Iic b) ∧
        ∀ a ≤ b, vacant (bulk h) a g → OrbitLaw (bulk h) τ N (Ioc a b) := by
  let J := 10^20 + 40*M
  have hj : 10^20 ≤ J := by unfold J; linarith
  have ht : M ≤ J := by unfold J; linarith
  obtain ⟨C,L,hC,hL,hm⟩ := orbit_arithmetic J (by linarith)
  refine ⟨C,max L (8*M),hC,by positivity,?_⟩
  intro G E _ _ _ _ _ _ q τ h n N a hs
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hs
  have hu : 8 ≤ side G/M := (le_div_iff₀ hM).mpr hl'
  obtain ⟨l,s⟩ := shortest_exists a.surj
  have hh : side G/J ≤ breadth (disp l) := by
    refine le_trans ?_ (s.width a.shape hu).1
    rw [div_div]
    exact div_le_div_of_nonneg_left (side_pos G).le (by positivity) (by unfold J;linarith)
  have hc (i j) (hz : J < sep (disp l) i j) := a.localComm i j fun z he =>
    (lt_of_le_of_lt ht hz).trans_le (by rw [sep,← he]; exact s.short z)
  have u : Micro (disp l) h n J := {
    grid := s.grid (a.shape.mono (by linarith)) hj
    herm := a.herm
    charge := a.charge
    bound := fun i => (a.bound i).trans ht
    amount := fun i => (a.amount i).trans ht
    disjoint := fun i j h => (hc i j h).1
    off := fun i j h => (hc i j h).2
    abelian := a.abelian
    conserve := fun i => by
      change Commute _ (totalQ n)
      rw [a.fixed]
      exact (Commute.one_right _).smul_right _
    integer := integral_sum a.integer a.abelian
  }
  exact hm u hh hl a.translations a.homogeneous a.covariant a.integer a.fixed

end Holsm
