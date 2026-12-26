module

public import Holsm.Surface
public import Holsm.Planar

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {B : ℕ → Box} {E₀ : ℕ → ℝ} {J C T : ℝ}

namespace Tiled

lemma upper (h : Tiled B E₀ C) (m : ∀ i, (B i).Physical J) (ht : 0 ≤ T) (i : ℕ) :
    pressure (m i) (E₀ i) T ≤ (T+1)*C := by
  have hv := vol_pos (B i).G
  apply pressure_bound _ ht
  · obtain ⟨d,hd,hC,hh⟩ := h.sites
    have hp : 0 < (d:ℝ) := by exact_mod_cast hd
    refine (Nat.cast_le.mpr (hh i)).trans ?_
    rw [Nat.cast_pow,← Real.exp_log (show 0 < (d:ℝ)^Fintype.card (B i).G by positivity),
      Real.log_pow,Real.exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_right hC hv.le
  obtain ⟨g,hg,hb⟩ := h.terms i
  obtain ⟨x,hx,hy⟩ := (m i).bottom
  have hl : ‖bulk g‖ ≤ C*vol (B i).G := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ C (fun i _ => hb i)).trans ?_)
    rw [nsmul_eq_mul,Finset.card_univ,mul_comm C]
    exact le_rfl
  have hs := energy_abs hl hx
  have he : bulk g x = (E₀ i:ℂ) • x := by rw [← hg,add_apply,hy,zero_add]; rfl
  rw [eig_energy he,hx,one_pow,mul_one] at hs
  exact (neg_le_abs _).trans hs

def limit (m : ∀ i, (B i).Physical J) (E₀ : ℕ → ℝ) (T : ℝ) :=
  limsup (fun i => pressure (m i) (E₀ i) T) atTop

theorem exists_pressure (h : Tiled B E₀ C) (m : ∀ i, (B i).Physical J) (ht : 0 ≤ T) :
    Tendsto (fun i => pressure (m i) (E₀ i) T) atTop (𝓝 (limit m E₀ T)) := by
  let U := (T+1)*C
  have hc := h.pos
  have hu : 0 ≤ U := by unfold U; positivity
  apply one_sided_limit (h.upper m ht)
  intro ε he
  have hL : Tendsto (fun i => C^2/side (B i).G) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h.large
  have hε : 0 < ε/2 := by positivity
  filter_upwards [h.tiling,hL.eventually (ge_mem_nhds hε)] with i hi hu'
  have hR : Tendsto (fun j => (C^2+C*U)*side (B i).G/side (B j).G) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.large
  filter_upwards [hi,hR.eventually (ge_mem_nhds hε)] with j hj hv'
  obtain ⟨d⟩ := hj
  exact (d.surface (m i) (m j) hc ht hu (h.upper m ht i)).trans (add_le_add le_rfl
    ((add_le_add hu' hv').trans_eq (by ring)))

end Tiled

/-- Ordinary thermodynamic pressures, at every nonnegative temperature.
Zero temperature is taken from the true unshifted minimum. -/
theorem thermodynamic_pressure (P : Planar) (m : ∀ i, (B i).Physical J)
    (f : ∀ᶠ i in atTop, P.compatibleBox (B i) J) (t : Tiled B E₀ C) :
    ∃ p : ℝ → ℝ,
      Tendsto (fun i => -E₀ i/vol (B i).G) atTop (𝓝 (p 0)) ∧
      (∀ T > 0, Tendsto (fun i => pressureAt (m i) (E₀ i) T) atTop (𝓝 (p T))) ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀, c*T^4 ≤ p T-p 0 := by
  let p := Tiled.limit m E₀
  have h₀ : Tendsto (fun i => -E₀ i/vol (B i).G) atTop (𝓝 (p 0)) := by
    simpa only [pressure_zero] using t.exists_pressure m (le_refl (0:ℝ))
  have h (T) (ht : 0 < T) : Tendsto (fun i => pressureAt (m i) (E₀ i) T) atTop (𝓝 (p T)) := by
    simpa only [pressure_at _ _ ht] using t.exists_pressure m ht.le
  let b : Thermodynamic P.net J := ⟨B,m,f.mono fun _ h => P.fits h,t.large⟩
  obtain ⟨c,T₀,hc,ht,hp⟩ := pressure_limit P.net P.bottom P.interior b
  exact ⟨p,h₀,h,c,T₀,hc,ht,fun T hT => hp T hT E₀ _ _ h₀ (h T hT.1)⟩

end Holsm
