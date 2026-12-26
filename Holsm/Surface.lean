module

public import Holsm.Cover

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

lemma one_sided_limit {x : ℕ → ℝ} {U : ℝ} (hu : ∀ i, x i ≤ U)
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ᶠ j in atTop, x i ≤ x j + ε) :
    Tendsto x atTop (𝓝 (limsup x atTop)) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop x := isBoundedUnder_of_eventually_le (Eventually.of_forall hu)
  obtain ⟨i,hi⟩ := (h 1 zero_lt_one).exists
  have hl : IsBoundedUnder (· ≥ ·) atTop x :=
    isBoundedUnder_of_eventually_ge (a:=x i - 1) (hi.mono fun j hj => by linarith)
  rw [tendsto_order]
  refine ⟨fun y hy => ?_,fun y hy => eventually_lt_of_limsup_lt hy hb⟩
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  obtain ⟨i,hz'',hi⟩ := ((frequently_lt_of_lt_limsup hl.isCoboundedUnder_le hz').and_eventually
    (h ((z-y)/2) (by linarith))).exists
  exact hi.mono fun _ hh => by linarith

variable {a b : Box} {J K e f C T : ℝ}

def pressure (p : a.Physical J) (e T : ℝ) := logTrace p.pos.1 e T / vol a.G

lemma pressure_zero (p : a.Physical J) (e : ℝ) : pressure p e 0 = -e / vol a.G := by
  simp [pressure,logTrace]

lemma pressure_at (p : a.Physical J) (e : ℝ) (ht : 0 < T) :
    pressure p e T = pressureAt p e T := by
  have h := pressure_shift p e ht
  unfold Box.pressureGain at h
  rw [neg_div] at h
  rw [pressure,logTrace,sub_div]
  linarith

lemma pressure_bound (p : a.Physical J) (ht : 0 ≤ T)
    (hd : (finrank ℂ a.E:ℝ) ≤ Real.exp (C*vol a.G)) (he : -e ≤ C*vol a.G) :
    pressure p e T ≤ (T+1)*C := by
  have hm (i : Idx a.E) (_ : i ∈ (Finset.univ : Finset (Idx a.E))) :
      Real.exp (-ev p.pos.1 i/T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (p.pos.nonneg i)) ht)
  have hh : thermal p.pos.1 T ≤ Real.exp (C*vol a.G) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hm).trans ?_
    simpa only [nsmul_eq_mul,Finset.card_univ,Idx,Fintype.card_fin,mul_one] using hd
  have hl := (Real.log_le_iff_le_exp (p.thermal_pos T)).mpr hh
  rw [pressure,logTrace,div_le_iff₀ (vol_pos _)]
  linarith only [mul_le_mul_of_nonneg_left hl ht,he]

lemma Cover.surface (d : Cover a b e f C) (p : a.Physical J) (q : b.Physical K)
    (hc : 0 < C) (ht : 0 ≤ T) {U : ℝ} (hu : 0 ≤ U) (hh : pressure p e T ≤ U) :
    pressure p e T ≤ pressure q f T + (C^2/side a.G + (C^2+C*U)*side a.G/side b.G) := by
  have ha := side_pos a.G
  have hb := side_pos b.G
  have hv := vol_pos a.G
  have hw := vol_pos b.G
  have he : vol a.G * pressure p e T = logTrace p.pos.1 e T := mul_div_cancel₀ _ hv.ne'
  have he' : vol b.G * pressure q f T = logTrace q.pos.1 f T := mul_div_cancel₀ _ hw.ne'
  have hz := d.log_bound p q hc ht
  rw [← he,← he',Cover.error] at hz
  have hl : (vol b.G-d.n*vol a.G)*pressure p e T ≤ C*side a.G*side b.G*U :=
    (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr d.packed)).trans
      (mul_le_mul_of_nonneg_right d.leftover hu)
  have hn : (d.n:ℝ)*side a.G ≤ vol b.G/side a.G := by
    rw [le_div_iff₀ ha,mul_assoc,← sq,side_sq]
    exact d.packed
  apply le_of_mul_le_mul_left _ hw
  have hd : vol b.G*((C^2+C*U)*side a.G/side b.G) =
      (C^2+C*U)*side a.G*side b.G := by rw [← side_sq]; field_simp
  rw [mul_add,mul_add,hd,show vol b.G*(C^2/side a.G) = C^2*(vol b.G/side a.G) by ring]
  linarith only [hz,hl,mul_le_mul_of_nonneg_left hn (sq_nonneg C)]

end Holsm
