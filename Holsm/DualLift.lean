module

public import Holsm.Shortest
public import Holsm.Variance

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : Site →+ G} {l : G → Site} {u v : Site} {x y : G} {R : ℝ}

def e₁ : Site := (1,0)
def e₂ : Site := (0,1)
@[simp] lemma xy_e₁ : xy e₁ = axis := by simp [xy,e₁,axis]
@[simp] lemma xy_e₂ : xy e₂ = north := by simp [xy,e₂,north]

lemma phase_sum (a b : ℝ) : phase (a+b) 1 = phase a 1 * phase b 1 := by
  simp only [phase,mul_one,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma phase_zpow (a : ℝ) (z : ℤ) : phase (a*(z:ℝ)) 1 = (phase a 1)^z := by
  simp only [phase,mul_one,Complex.ofReal_mul,Complex.ofReal_intCast,← Complex.exp_int_mul]
  ring_nf

omit [Fintype G] in
lemma Shortest.matching (s : Shortest q l) {p : AddChar G ℂ} {z : Plane}
    (ha : p (q e₁) = phase z.1 1) (hb : p (q e₂) = phase z.2 1) :
    matchesAt (disp l) p z := by
  have hh (t : Site) : p (q t) = phase (pairing z (xy t)) 1 := by
    have he : t.1 • e₁+t.2 • e₂ = t := by ext <;> simp [e₁,e₂]
    conv_lhs => rw [← he]
    rw [map_add,map_zsmul,map_zsmul,p.map_add_eq_mul,p.map_zsmul_eq_zpow,
      p.map_zsmul_eq_zpow,ha,hb,← phase_zpow,← phase_zpow,← phase_sum]
    rfl
  intro x
  simpa only [s.section',disp] using hh (l x)

lemma near_arg (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t, z = phase (a+t) 1 ∧ |t| ≤ Real.pi ∧ |t| ≤ 2*‖z-phase a 1‖ := by
  let u := z / phase a 1
  have hu : ‖u‖ = 1 := by rw [norm_div,hz,phase_norm,div_one]
  have h₀ : phase a 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  have hh : phase u.arg 1 = u := by
    simpa only [phase,mul_one,hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u
  refine ⟨u.arg,by rw [phase_sum,hh,mul_div_cancel₀ _ h₀],Complex.abs_arg_le_pi _,?_⟩
  refine (half_phase _ (Complex.abs_arg_le_pi u)).trans_eq ?_
  rw [hh,show u-1 = (z-phase a 1)/phase a 1 by rw [sub_div,div_self h₀],
    norm_div,phase_norm,div_one]

lemma Shortest.reciprocal (s : Shortest q l) (p : AddChar G ℂ) (a : Plane) :
    ∃ z, matchesAt (disp l) p z ∧ ‖z-a‖ ≤ Real.pi ∧
      ‖z-a‖ ≤ 2*max ‖p (q e₁)-phase a.1 1‖ ‖p (q e₂)-phase a.2 1‖ := by
  obtain ⟨t,ht,ht₁,ht₂⟩ := near_arg a.1 (p.norm_apply (q e₁))
  obtain ⟨v,hv,hv₁,hv₂⟩ := near_arg a.2 (p.norm_apply (q e₂))
  refine ⟨(a.1+t,a.2+v),s.matching ht hv,?_⟩
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,Real.norm_eq_abs]
  refine ⟨max_le ht₁ hv₁,max_le (ht₂.trans ?_) (hv₂.trans ?_)⟩
  · exact mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two

lemma Shortest.zone (s : Shortest q l) (p : AddChar G ℂ) :
    ∃ z, matchesAt (disp l) p z ∧ ‖z‖ ≤ Real.pi := by
  obtain ⟨z,hz,hz₁,_⟩ := s.reciprocal p 0
  exact ⟨z,hz,by simpa using hz₁⟩

end Holsm
