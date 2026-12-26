module

public import Holsm.Electrical

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

def agrees (X Y : UniformTests) : Prop :=
  ∀ R r v, Tendsto (fun i => X R r v i - Y R r v i) atTop (𝓝 0)

lemma opticalBM.congr {X Y : UniformTests} (h : opticalBM X) (ha : agrees X Y) :
    opticalBM Y := by
  obtain ⟨F,hf,hb⟩ := h
  refine ⟨F,?_,hb⟩
  filter_upwards [hf] with r hr
  intro v hv ε he
  filter_upwards [hr v hv (ε/2) (by positivity)] with R hR
  filter_upwards [hR,(ha R r v).abs.eventually (ge_mem_nhds
    (show |(0:ℝ)| < ε/2 by rw [abs_zero];positivity))] with i hi h₀
  rw [abs_sub_comm] at h₀
  exact (abs_sub_le _ (X R r v i) _).trans ((add_le_add h₀ hi).trans_eq (by ring))

variable {ι : Type} [Fintype ι] {ρ : ι → Plane} {J : ℝ}
variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}
variable {T : ∀ i, (S i).G → Op (S i).E} {k₀ : ∀ i, AddChar (S i).G ℂ}

def canonicalTests (m : ∀ i, Canonical (S i) (A i) J (T i) (k₀ i)) (ρ : ι → Plane) :
    UniformTests := fun R r v i =>
  Ward.kubo (S i).d (S i).h (m i).atoms.herm (A i) (S i).inside J ρ
    (fun X => ⟪(S i).Ω,X (S i).Ω⟫_ℂ) R r v

/-- Open-shell multiplicity for a quasi-ground sequence with the given local limit.
The only local observables tested are the uniform Peierls observables. -/
theorem electric_shell (m : ∀ i, Canonical (S i) (A i) J (T i) (k₀ i))
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (S i).Ω ∈ levels (S i).K (Icc 0 (ε i)))
    {X : UniformTests} (hx : agrees X (canonicalTests m ρ)) (hb : opticalBM X) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (S i).G ℂ, (k - k₀ i) ∈ mesh (S i).d 0 (c*E) →
      vol (S i).G ^ b ≤
        (countAt (S i).K (T i) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) :=
  canonical_shell m l g hu he (Ward.optical_density (fun i => (m i).obs) ha hρ l g
    (full_mask (fun i => (m i).full)) (quasi_ground m hu he) (hb.congr hx))

theorem uniform_shell (m : ∀ i, Canonical (S i) (A i) J (T i) (k₀ i))
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    {ε : ℕ → ℝ} (hu : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, (S i).Ω ∈ levels (S i).K (Icc 0 (ε i)))
    (hb : opticalBM (canonicalTests m ρ)) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (S i).G ℂ, (k - k₀ i) ∈ mesh (S i).d 0 (c*E) →
      vol (S i).G ^ b ≤
        (countAt (S i).K (T i) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) :=
  electric_shell m ha hρ l g hu he (fun _ _ _ => by simp) hb

end Holsm
