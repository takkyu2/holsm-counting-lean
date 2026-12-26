module

public import Holsm.Lehmann

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι : Type} [Fintype ι] {J : ℝ} {ρ : ι → Plane}
  {b : Crystal ι} {B : ℕ → Crystal ι}

/-- Exact finite-volume spectral sum for the physical Peierls current.
The integer charge sector is already selected in the Hilbert space. -/
def Crystal.lehmann (m : b.Local J) (ρ : ι → Plane) (r : ℝ) (v : Plane) :=
  let X := Ward.dipole b.d ρ v
  Ward.contact b.source J b.B X -
    response m.pos.1 r (four 0 (Ward.current b.source J b.B X)) b.Ω / r^2

/-- Open-shell multiplicity under the two-sided infrared optical hypothesis on the
thermodynamic limit of the spectral sum for the normalized total current. -/
theorem crystal_shell (m : ∀ i, (B i).Local J) (g : growing (fun i => (B i).q))
    (he : ∀ i, (B i).K (B i).Ω = 0)
    {F : ℝ → Plane → ℝ} (hb : BM4 F)
    (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
      Tendsto (fun i => Crystal.lehmann (m i) ρ r v) atTop (𝓝 (F r v))) :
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
  refine lehmann_shell d ha hρ l w he hb ?_
  filter_upwards [hf] with r hr
  intro v hv
  refine (hr v hv).congr' (Eventually.of_forall fun i => ?_)
  obtain ⟨hc,hd⟩ := Ward.range_operators (d i).obs hh (m i).off (Ward.dipole (B i).d ρ v)
  simp only [Crystal.lehmann,Ward.lehmann,Ward.contact,hc,hd]

end Holsm
