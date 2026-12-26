module

public import Holsm.WardBin
public import Holsm.WardLimits

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

/-- Zero-momentum Peierls kernel at fixed positive frequency. First
volume, then the radius of the local Hamiltonian, then the compact-time
approximation. The frequency stays fixed in all three steps. -/
def uniformLimit (X : LocalTests) (F : ℝ → Plane → ℝ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : Plane, v = axis ∨ v = north →
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ᶠ R : ℝ in atTop, ∀ᶠ i in atTop,
      |X n R r v i - F r v| ≤ ε

def uniformBM (X : LocalTests) : Prop :=
  ∃ F, uniformLimit X F ∧ ∃ K > (0:ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
    r/K ≤ F r axis ∧ F r axis ≤ K*r ∧ F r north ≤ K*r

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {S : ℕ → Source} {A : ∀ i, ι → (S i).G → Op (S i).E}
variable {J R r T C t u δ : ℝ} {v q : Plane}

def tests (m : ∀ i, Observation (S i) (A i) J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (ρ : ι → Plane) : LocalTests :=
  fun n R r v i => uniformValue (m i) ha ρ n R r v

variable {F : ℝ → Plane → ℝ}

/-- Longitudinal Ward identity in the ordered weak limits. This uses no
continuity, conductivity or spectral input at nonzero momentum. -/
theorem longitudinal (m : ∀ i, Observation (S i) (A i) J)
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    (h : regularMask S) (hc : nearGround S) (hu : uniformLimit (tests m ha ρ) F) :
    matsubaraLimit S (measured m ρ) F := by
  have hj := (m 0).atoms.grid.jpos
  filter_upwards [hu,Ioc_mem_nhdsGT zero_lt_one] with r hr hr'
  intro v hv ε he
  have hv' : ‖v‖ = 1 := by rcases hv with rfl|rfl <;> simp
  have hp := hr'.1
  have hD : 0 < precision (stressBound J) (r^2) := by
    have := stress_pos hj
    unfold precision
    positivity
  let u := r^2*ε / precision (stressBound J) (r^2)
  have hu' : 0 < u := by unfold u; positivity
  have hu'' : precision (stressBound J) (r^2) * u ≤ r^2*ε :=
    (mul_div_cancel₀ _ hD.ne').le
  have hlim : Tendsto (fun n : ℕ => (15/16:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn,hn'⟩ := ((hr v hv u hu').and (hlim.eventually (ge_mem_nhds hu'))).exists
  obtain ⟨T,C,hT,hC,hf⟩ := approx_time n
  obtain ⟨R,hR,hR'⟩ := (hn.and ((eventually_ge_atTop 0).and (uniform_costs h hj hu' T C r))).exists
  filter_upwards [hR'.2] with t ht
  obtain ⟨ht,ht',ht₀,hb⟩ := ht
  have hp' := ht.1
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioc_mem_nhdsGT (show 0 < t^2 by positivity)]
    with δ hd hd'
  have hs := relative_readout m g (ward_error_limit hc J) hu' hp' (t • v) hd
  have ht₂ := relative_readout m g (current_error_limit m hc T C r) hu' hp' (t • v) hd
  filter_upwards [hR,hb,hs,ht₂,l.eventually (eventually_ge_atTop (R*pad J))] with i hi h₀ h₁ h₂ h₃
  have hw : R ≤ (S i).width (pad J) := (le_div_iff₀ (pad_pos hj)).mpr
    (h₃.trans (le_max_left ..))
  exact one_bin (m i) ha hρ hv' ht ht' hd'.2 ht₀ ⟨hR'.1,hw⟩ hT hC hr' hf
    hu' hn' hu'' h₀.1 h₀.2 h₁ h₂ hi

theorem uniformBM.density (m : ∀ i, Observation (S i) (A i) J)
    (ha : (Fintype.card ι:ℝ) ≤ J) (hρ : ∀ a, ‖ρ a‖ ≤ J)
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    (h : regularMask S) (hc : nearGround S) (hu : uniformBM (tests m ha ρ)) :
    BM34 S (measured m ρ) := by
  obtain ⟨F,hf,hb⟩ := hu
  exact ⟨F,longitudinal m ha hρ l g h hc hf,hb⟩

end Ward

end Holsm
