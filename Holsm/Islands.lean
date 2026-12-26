module

public import Holsm.LatticeOrbit
public import Holsm.Trace
public import Holsm.ChargeImage

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {T : G → Op E} {k : AddChar G ℂ} {W : Submodule ℂ E}
variable {a b : ℝ}
variable {N : ℤ}

lemma orbit_law (h : IsSelfAdjoint H) (t : Translations T) (hc : ∀ z, Commute (T z) H)
    {I : Set ℝ} (hm : ∀ k p, countAt H T k I = countAt H T (k+N • p) I) :
    OrbitLaw H T N I := by
  let m (k) := countAt H T k I
  refine ⟨hm,?_,fun hg => uniform_coprime m hm ?_⟩
  · rw [← count_sum h t hc]
    exact count_divisibility m hm
  · rwa [AddChar.card_eq]

lemma OrbitLaw.island (h : IsSelfAdjoint H) (t : Translations T) (hc : ∀ z, Commute (T z) H)
    (hl : OrbitLaw H T N (Iic a)) (hu : OrbitLaw H T N (Iic b)) (hab : a ≤ b) :
    OrbitLaw H T N (Ioc a b) := by
  apply orbit_law h t hc
  intro k p
  have he := count_add h hc k hab
  rw [hl.1 k p,hu.1 k p,← count_add h hc _ hab] at he
  exact Nat.add_left_cancel he

theorem orbit_arithmetic (J : ℝ) (hJ : 0 < J) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ {G E : Type} [AddCommGroup G] [Fintype G] [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
      {d : G → Plane} {τ h n : G → Op E} {N : ℤ},
      Micro d h n J → side G/J ≤ breadth d → L₀ ≤ side G →
      Translations τ → (∀ z i, τ z * h i = h (z+i) * τ z) →
      (∀ z i, τ z * n i = n (z+i) * τ z) →
      (∀ i, rot (n i) (2*Real.pi) = 1) → totalQ n = (N:ℝ) • 1 →
      let g := C * Real.log (side G)/side G
      ∀ b, vacant (bulk h) b g → OrbitLaw (bulk h) τ N (Iic b) ∧
        ∀ a ≤ b, vacant (bulk h) a g → OrbitLaw (bulk h) τ N (Ioc a b) := by
  obtain ⟨C,L,hC,hL,hm⟩ := lattice_orbit J hJ
  refine ⟨C,L,hC,hL,?_⟩
  intro G E _ _ _ _ _ _ d τ h n N u hreg hl t hh hn hz hq g
  have hc (z) : Commute (τ z) (bulk h) := by
    change _ * _ = _ * _
    rw [bulk,Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addLeft z) _ _ (hh z)
  have he : IsSelfAdjoint (bulk h) := u.bulk_star
  have h₀ (b) (hb : vacant (bulk h) b g) :=
    orbit_law he t hc (hm u hreg hl t hh hn hz hq hb le_rfl)
  intro b hb
  exact ⟨h₀ b hb,fun a ha ha' => (h₀ a ha').island he t hc (h₀ b hb) ha⟩

end Holsm
