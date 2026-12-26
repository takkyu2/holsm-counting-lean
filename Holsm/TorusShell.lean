module

public import Holsm.KuboRadius
public import Holsm.Crystal

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι : Type} [Fintype ι] {J : ℝ} {ρ : ι → Plane} {B : ℕ → Crystal ι}

/-- Open-shell multiplicity on periodic sectors with no fixed aspect ratio or rate of local convergence.
The absolute momentum k and the charge sector can vary with size. -/
theorem torus_shell (m : ∀ i, (B i).Local J) (g : growing (fun i => (B i).q))
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (B i).Ω ∈ levels (B i).K (Icc 0 (ε i)))
    (hb : opticalBM (torusTests m ρ)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (B i).G ℂ, (k - (B i).k) ∈ mesh (B i).d 0 (c*E) →
      vol (B i).G ^ b ≤
        (countAt (B i).K (B i).τ k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) := by
  let M := max J (10^20 + (Fintype.card ι:ℝ) + ‖ρ‖)
  have hh : J ≤ M := le_max_left ..
  have h₀ : 10^20 + (Fintype.card ι:ℝ)+‖ρ‖ ≤ M := le_max_right ..
  have ht := Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)
  have hM : 10^20 ≤ M := by linarith [norm_nonneg ρ]
  have ha : (Fintype.card ι:ℝ) ≤ M := by linarith [norm_nonneg ρ]
  have hρ (a : ι) : ‖ρ a‖ ≤ M := (norm_le_pi_norm ρ a).trans (by linarith)
  let d := fun i => (m i).canonical hh hM
  obtain ⟨l,w⟩ := growing.sizes (A:=fun i => (B i).G) (z:=fun i => (B i).l)
    g (fun i => (m i).shortest)
  have hv : torusTests m ρ = canonicalTests d ρ := by
    funext R r v i
    exact Ward.range_eq (d i).obs hh (m i).off ρ R r v
  rw [hv] at hb
  exact uniform_shell d ha hρ l w hu he hb

end Holsm
