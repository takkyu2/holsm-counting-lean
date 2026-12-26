module

public import Holsm.Quasi

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι : Type} [Fintype ι] {ρ : ι → Plane} {J : ℝ}
variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}
variable {T : ∀ i, (S i).G → Op (S i).E} {k₀ : ∀ i, AddChar (S i).G ℂ}

lemma Orbitals.increase {G E : Type} [AddCommGroup G] [Fintype G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : G → Plane} {h : G → Op E}
    {B : ι → G → Op E} (a : Orbitals d h B J) {L : ℝ} (hl : J ≤ L) :
    Orbitals d h B L where
  grid := a.grid.increase hl
  herm := a.herm
  charge := a.charge
  bound i := (a.bound i).trans hl
  amount i j := (a.amount i j).trans hl
  disjoint i j hh := a.disjoint i j (hl.trans_lt hh)
  off k i j hh := a.off k i j (hl.trans_lt hh)
  abelian := a.abelian
  conserve := a.conserve
  integer := a.integer

lemma Canonical.increase {s : Source} {B : ι → s.G → Op s.E} {τ : s.G → Op s.E}
    {k : AddChar s.G ℂ} (m : Canonical s B J τ k) {L : ℝ} (hl : J ≤ L) :
    Canonical s B L τ k := {m with atoms := m.atoms.increase hl}

lemma quasi_ground (m : ∀ i, Canonical (S i) (A i) J (T i) (k₀ i))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (S i).Ω ∈ levels (S i).K (Icc 0 (ε i))) : nearGround S :=
  squeeze_zero (fun _ => norm_nonneg _)
    (fun i => low_norm (m i).pos.1 (m i).unit (he i)) (by simpa using hu.abs)

/-- Fixed absolute energy, arbitrary relative width, arbitrary power,
all momenta in the cone, with arbitrary fixed intracell positions. -/
theorem canonical_shell (m : ∀ i, Canonical (S i) (A i) J (T i) (k₀ i))
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (S i).Ω ∈ levels (S i).K (Icc 0 (ε i)))
    (h : BM34 S (measured (fun i => (m i).obs) ρ)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (S i).G ℂ, (k - k₀ i) ∈ mesh (S i).d 0 (c*E) →
      vol (S i).G ^ b ≤
        (countAt (S i).K (T i) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) := by
  let R := J + Fintype.card ι + ‖ρ‖
  have hj := (m 0).atoms.grid.jpos
  have hr : J ≤ R := by unfold R; linarith [norm_nonneg ρ, Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]
  have h₁ : (Fintype.card ι:ℝ) ≤ R := by unfold R; linarith [norm_nonneg ρ]
  have h₂ (i : ι) : ‖ρ i‖ ≤ R := (norm_le_pi_norm ρ i).trans (by
    unfold R; linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)])
  choose z hz using fun i => stencil_exists ((m i).atoms.grid.increase hr) h₁ h₂
  have h₃ : J ≤ 3*R := by linarith
  let M := fun i => (m i).increase h₃
  let N := observationNet (fun i => (M i).obs) hz l g (full_mask (fun i => (m i).full))
    (quasi_ground m hu he) h
  exact shell_count N T k₀ (fun i => (M i).sector (hz i))

end Holsm
