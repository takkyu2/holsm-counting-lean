module

public import Holsm.Comparable

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J : ℝ} {s : ℕ → Source}
variable {z : ∀ i, κ → (s i).G} {B : ∀ i, ι → (s i).G → Op (s i).E}

def orbitalResponse (m : ∀ i, Realized (s i) J) (ρ : ι → Plane)
    (B : ∀ i, ι → (s i).G → Op (s i).E) : Readout s :=
  fun r q i p => response (m i).pos.1 r (physicalMode q p ρ (mask (s i) (B i))) (s i).Ω

def regularMask (s : ℕ → Source) : Prop :=
  ∀ R > (0:ℝ), Tendsto (fun i => ((s i).edge R).card / vol (s i).G) atTop (𝓝 0)

def nearGround (s : ℕ → Source) : Prop :=
  Tendsto (fun i => ‖(s i).K (s i).Ω‖) atTop (𝓝 0)

lemma nearGround.cold (m : ∀ i, Realized (s i) J) (h : nearGround s) :
    Tendsto (fun i => energy (s i).K (s i).Ω) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => (m i).pos.2 _) (fun i => ?_) h
  refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_))
  rw [(m i).unit,one_mul]

open Decorated in
lemma orbital_comparison (m : ∀ i, Realized (s i) J)
    (a : ∀ i, Decorated (s i) ρ (z i) w (B i) J)
    (g : Tendsto (fun i => breadth (s i).d) atTop atTop)
    (hi : regularMask s) (hc : nearGround s) :
    comparable s (orbitalResponse m ρ B) (cellResponse m) := by
  have hj := (m 0).micro.grid.jpos
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  intro v hv ε he
  have hv' : ‖v‖ = 1 := hv.elim (by rintro rfl; simp) (by rintro rfl; simp)
  have hg : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun t : ℝ => 2*t*J) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hg.const_mul 2).mul_const J
  have hu : Tendsto (fun t : ℝ => 4*offsetCost J*t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hg.pow 2).const_mul (4*offsetCost J)
  filter_upwards [hl.eventually (ge_mem_nhds zero_lt_one),
    hu.eventually (ge_mem_nhds (show 0 < ε/2 by positivity)),self_mem_nhdsWithin] with t ht ht' hp
  change 0 < t at hp
  let q := t • v
  have hq : ‖q‖ = t := by rw [norm_smul,Real.norm_of_nonneg hp.le,hv',mul_one]
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioc_mem_nhdsGT (show 0 < t^2 by positivity)] with δ hd hd'
  have hx : Tendsto (fun i => 2*(J*(J*‖(s i).K (s i).Ω‖))) atTop (𝓝 0) := by
    simpa using (((show Tendsto _ _ _ from hc).const_mul J).const_mul J).const_mul 2
  have hy : Tendsto (fun i => 4*(((s i).edge J).card / vol (s i).G * fringeCost J)) atTop (𝓝 0) := by
    simpa using ((hi J hj).mul_const (fringeCost J)).const_mul 4
  filter_upwards [relative_small m g hx zero_lt_one q hd,
    relative_small m g hy (show 0 < ε/2*t^2 by positivity) q hd] with i hx' hy'
  have h₁ : 2*vol (s i).G*(J*(J*‖(s i).K (s i).Ω‖)) ≤ ((mesh (s i).d q δ).card:ℝ) := by
    linarith only [hx']
  have h₂ := (a i).discrepancy (m i) hr (q:=q) (by rwa [hq]) (by rw [hq]; exact hd'.2) h₁
  have he' : 4*(((s i).edge J).card * fringeCost J) ≤ (mesh (s i).d q δ).card*(ε/2*t^2) := by
    refine le_trans (le_of_eq ?_) hy'
    have hh := vol_pos (s i).G
    field_simp
  apply response_swap_sum (m i).pos r (fun p => physicalMode q p ρ (mask (s i) (B i)))
    (fun p => four p (s i).probe) (s i).Ω (mesh (s i).d q δ)
  dsimp only at h₂
  rw [hq] at h₂
  linear_combination 2*h₂ + he' + (mesh (s i).d q δ).card*t^2*ht'

theorem BM34.interpolate (m : ∀ i, Realized (s i) J)
    (a : ∀ i, Decorated (s i) ρ (z i) w (B i) J)
    (g : Tendsto (fun i => breadth (s i).d) atTop atTop)
    (hi : regularMask s) (hc : nearGround s) (hb : BM34 s (orbitalResponse m ρ B)) :
    Holsm.infrared s (cellResponse m) :=
  hb.infrared.of_comparable (orbital_comparison m a g hi hc)

end Holsm
