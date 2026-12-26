module

public import Holsm.Thermodynamics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Box

variable {b : Box} {J T : ℝ} (p : b.Physical J)

def probability (T : ℝ) (i : Idx b.E) :=
  Real.exp (-ev p.pos.1 i/T)/thermal p.pos.1 T

def gibbsEntropy (T : ℝ) :=
  (∑ i, -probability p T i * Real.log (probability p T i))/vol b.G

lemma sum_probability (T : ℝ) : ∑ i, probability p T i = 1 := by
  unfold probability
  rw [← Finset.sum_div]
  exact div_self (p.thermal_pos T).ne'

lemma gibbs_bound (ht : 0 < T) :
    pressureGain p T ≤ T*gibbsEntropy p T := by
  have he (i : Idx b.E) : probability p T i * Real.log (thermal p.pos.1 T) ≤
      -probability p T i * Real.log (probability p T i) := by
    have hh : 0 < probability p T i :=
      div_pos (Real.exp_pos _) (p.thermal_pos T)
    have hx : Real.log (probability p T i) =
        -ev p.pos.1 i/T - Real.log (thermal p.pos.1 T) := by
      rw [probability,Real.log_div (Real.exp_ne_zero _) (p.thermal_pos T).ne',Real.log_exp]
    rw [hx,neg_mul,← mul_neg,neg_div]
    exact mul_le_mul_of_nonneg_left (by linarith [div_nonneg (p.pos.nonneg i) ht.le]) hh.le
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
  rw [← Finset.sum_mul,sum_probability,one_mul] at hh
  rw [pressureGain,gibbsEntropy,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh ht.le) (vol_pos _).le

end Box

theorem gibbs_entropy_liminf (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    {J : ℝ} (b : Thermodynamic N J) :
    ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀,
      (↑(c*T^3) : EReal) ≤ liminf (fun i => (Box.gibbsEntropy (b.model i) T : EReal)) atTop := by
  obtain ⟨c,T₀,hc,ht,h⟩ := b.pressure hb hi
  refine ⟨c,T₀,hc,ht,fun T hT => ?_⟩
  refine le_liminf_of_le (h:= ?_)
  filter_upwards [h T hT] with i hi'
  apply EReal.coe_le_coe
  apply le_of_mul_le_mul_left _ hT.1
  exact le_trans (le_of_eq (by ring)) (hi'.trans (Box.gibbs_bound (b.model i) hT.1))

end Holsm
