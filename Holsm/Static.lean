module

public import Holsm.ComplexMean

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

namespace LocalDynamics

variable {s : Source} {J R D r T C : ℝ} {A : s.G → Op s.E}
variable {F : ℝ → ℝ}

def bins (m : LocalDynamics s J A) (F : ℝ → ℝ) (r : ℝ) (q : Plane) (δ : ℝ) :=
  ∑ p ∈ mesh s.d q δ, sample m.pos.1 F r (four p A) s.Ω

lemma estimate (m : LocalDynamics s J A) (ht : 0 < T) (hc : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0)
    (hR : R ∈ Icc 0 (s.width J)) {q : Plane} {δ ε : ℝ} (hd : δ ≤ 1)
    (hu : 2*totalScale J T C r * δ + totalScale J T C r * exp (-4*R) ≤ ε/2)
    (he : vol s.G * readingError J T C r (energy s.K s.Ω) ≤
      (mesh s.d q δ).card * (ε/2)) :
    |m.bins F r q δ - (mesh s.d q δ).card * m.localValue F r R q| ≤
      (mesh s.d q δ).card * ε := by
  let S := mesh s.d q δ
  let X p := sample m.pos.1 F r (four p A) s.Ω
  let Y p := energy (signed m.pos.1 F r (four p A)) s.Ω
  have h₁ : |∑ p ∈ S, Y p - ∑ p ∈ S, X p| ≤ S.card*(ε/2) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
        ((m.sum_error ht hc hr hf).trans he))
  have h₂ : |∑ p ∈ S, Y p - S.card * m.localValue F r R q| ≤ S.card*(ε/2) := by
    rw [← show ∑ _p ∈ S, m.localValue F r R q = S.card * m.localValue F r R q by simp,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    exact (Finset.sum_le_card_nsmul _ _ _ fun p hp =>
      (m.bin_error ht hc hr hf hR hd hp).trans hu).trans_eq (by rw [nsmul_eq_mul])
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le _ (∑ p ∈ S, Y p) _).trans ((add_le_add h₁ h₂).trans_eq (by unfold S; ring))

variable {S : ℕ → Source} {B : ∀ i, (S i).G → Op (S i).E}

lemma static_approx (m : ∀ i, LocalDynamics (S i) J (B i))
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    (h : Tendsto (fun i => energy (S i).K (S i).Ω) atTop (𝓝 0))
    (hr : 0 < r) (hf : finiteTime (fun z => (F z:ℂ))) (q : Plane) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop,
      let N := ((mesh (S i).d q δ).card:ℝ)
      0 < N ∧ |(m i).bins F r q δ - N*(m i).localValue F r R q| ≤ N*ε := by
  obtain ⟨T,C,ht,hc,hf⟩ := hf
  have hj := (m 0).grid.jpos
  let D := totalScale J T C r
  have hD : 0 < D := mul_pos (corrScale_pos hj ht hc hr) (by positivity)
  have hlim : Tendsto (fun R : ℝ => D*exp (-4*R)) atTop (𝓝 0) := by
    have hb : Tendsto (fun R : ℝ => -4*R) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    simpa using (tendsto_exp_atBot.comp hb).const_mul D
  have hε : 0 < ε/4 := by positivity
  filter_upwards [eventually_ge_atTop 0,hlim.eventually (ge_mem_nhds hε)] with R hR hR'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioc_mem_nhdsGT (div_pos hε (show 0 < 2*D by positivity))]
    with δ hd hd'
  have hδ := hd.1
  have hk : Tendsto (fun i => J / breadth (S i).d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g
  have hE : Tendsto (fun i => readingError J T C r (energy (S i).K (S i).Ω)) atTop (𝓝 0) := by
    unfold readingError
    simpa using (((h.const_mul (2*(T/r))).sqrt.const_mul (J^2)).const_mul C).const_mul (2*r*J^2)
  filter_upwards [l.eventually (eventually_ge_atTop (R*J)),hk.eventually (ge_mem_nhds hδ),
    hE.eventually (ge_mem_nhds (show 0 < δ^2/J*(ε/2) by positivity))] with i hL hG hE'
  have hv := vol_pos (S i).G
  have hN := (m i).grid.dual q δ hG hd.2
  have hw : R ≤ (S i).width J := (le_div_iff₀ hj).mpr (hL.trans (le_max_left ..))
  refine ⟨lt_of_lt_of_le (by positivity) hN,(m i).estimate ht hc hr hf ⟨hR,hw⟩ hd.2 ?_ ?_⟩
  · have hu := (le_div_iff₀' (by positivity : 0 < 2*D)).mp hd'.2
    change 2*D*δ + D*exp (-4*R) ≤ ε/2
    linarith only [hu,hR']
  exact (mul_le_mul_of_nonneg_left hE' hv.le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hN (by positivity)))

end LocalDynamics

end Holsm
