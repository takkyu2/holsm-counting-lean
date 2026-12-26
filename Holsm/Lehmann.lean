module

public import Holsm.Whole
public import Holsm.TorusShell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane} {v : Plane} {J r : ℝ}
variable {s : Source} {B : ι → s.G → Op s.E}
variable {T : s.G → Op s.E} {k : AddChar s.G ℂ}

/-- Finite-volume Peierls formula at zero wave vector. The normalized
total current is the zero Fourier mode, with the factor 1/√V. -/
def lehmann (m : Canonical s B J T k) (ρ : ι → Plane) (r : ℝ) (v : Plane) :=
  let X := dipole s.d ρ v
  contact s J B X - response m.pos.1 r (four 0 (current s J B X)) s.Ω / r^2

theorem fixed_frequency (hj : 0 < J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s : Source} {B : ι → s.G → Op s.E}
      {T : s.G → Op s.E} {k : AddChar s.G ℂ} (m : Canonical s B J T k),
      s.K s.Ω = 0 → R*pad J ≤ side s.G →
      |inBox m.obs ρ R r v - lehmann m ρ r v| ≤ ε := by
  filter_upwards [LocalDynamics.localized (pad_pos hj) hr
    (show 0 < ε*r^2 by positivity)] with R hx
  intro S A U p m hm hl
  let M := dynamics m.obs ha (dipole_small m.atoms.grid hρ hv)
  have hh := hx M m.ham (current_herm m.obs ρ v) hl
  rw [M.whole_ground hm hr] at hh
  rw [inBox_eq m.obs ha hρ hv,lehmann,sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos
    (sq_pos_of_pos hr)]
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr hh

variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}
variable {U : ∀ i, (S i).G → Op (S i).E} {p : ∀ i, AddChar (S i).G ℂ}

/-- At any fixed positive frequency the local formula has exactly the
same limit as the ordinary full-current spectral sum. -/
theorem lehmann_limit (m : ∀ i, Canonical (S i) (A i) J (U i) (p i))
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    (hl : Tendsto (fun i => side (S i).G) atTop atTop)
    (he : ∀ i, (S i).K (S i).Ω = 0) (hv : ‖v‖ = 1) (hr : 0 < r) (u : ℝ) :
    (∀ ε > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ᶠ i in atTop,
      |canonicalTests m ρ R r v i-u| ≤ ε) ↔
    Tendsto (fun i => lehmann (m i) ρ r v) atTop (𝓝 u) := by
  have h (ε : ℝ) (hp : 0 < ε) : ∀ᶠ R : ℝ in atTop, ∀ᶠ i in atTop,
      |canonicalTests m ρ R r v i - lehmann (m i) ρ r v| ≤ ε := by
    filter_upwards [fixed_frequency (m 0).atoms.grid.jpos ha hρ hv hr hp] with R hh
    filter_upwards [hl.eventually (eventually_ge_atTop (R*pad J))] with i hL
    exact hh (m i) (he i) hL
  constructor
  · intro h'
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have ha' : 0 < ε/3 := by positivity
    obtain ⟨R,hR,hR'⟩ := ((h _ ha').and (h' _ ha')).exists
    filter_upwards [hR,hR'] with i h₁ h₂
    rw [Real.dist_eq]
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ _ _).trans_lt ((add_le_add h₁ h₂).trans_lt (by linarith))
  · intro h' ε hε
    have ha' : 0 < ε/2 := by positivity
    filter_upwards [h _ ha'] with R hR
    filter_upwards [hR,Metric.tendsto_nhds.mp h' _ ha'] with i h₁ h₂
    rw [Real.dist_eq] at h₂
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂.le).trans_eq (by ring))

end Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane} {J : ℝ}
variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}
variable {U : ∀ i, (S i).G → Op (S i).E} {p : ∀ i, AddChar (S i).G ℂ}

/-- Open-shell counting from just the vanishing-frequency behavior of
the thermodynamic spectral sum for the total current. -/
theorem lehmann_shell (m : ∀ i, Canonical (S i) (A i) J (U i) (p i))
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    (hl : Tendsto (fun i => side (S i).G) atTop atTop)
    (hw : Tendsto (fun i => breadth (S i).d) atTop atTop)
    (he : ∀ i, (S i).K (S i).Ω = 0)
    {F : ℝ → Plane → ℝ} (hb : BM4 F)
    (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
      Tendsto (fun i => Ward.lehmann (m i) ρ r v) atTop (𝓝 (F r v))) :
    ∃ c > 0, ∀ E > 0, ∀ δ ∈ Ioo (0:ℝ) (1/2), ∀ b > (0:ℝ),
    ∀ᶠ i in atTop, ∀ k : AddChar (S i).G ℂ, (k - p i) ∈ mesh (S i).d 0 (c*E) →
      vol (S i).G ^ b ≤
        (countAt (S i).K (U i) k (Ioo ((1-δ)*E) ((1+δ)*E)) : ℝ) := by
  have hu : ∀ i, (S i).Ω ∈ levels (S i).K (Icc 0 (0:ℝ)) := by
    intro i
    exact level_mem (e:=0) ⟨le_rfl,le_rfl⟩ (by simp [he])
  refine uniform_shell m ha hρ hl hw tendsto_const_nhds hu (hb.optical ?_)
  filter_upwards [hf,self_mem_nhdsWithin] with r h' hr
  intro v hv
  have hv' : ‖v‖ = 1 := by rcases hv with rfl|rfl <;> simp
  exact (Ward.lehmann_limit m ha hρ hl he hv' hr _).mpr (h' v hv)

end Holsm
