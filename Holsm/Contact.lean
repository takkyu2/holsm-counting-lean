module

public import Holsm.QuadCompare
public import Holsm.ContinuityEq

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

namespace Holsm

namespace Ward

variable {ι : Type} [Fintype ι] {ρ : ι → Plane}
variable {s : Source} {J M r t δ : ℝ} {B : ι → s.G → Op s.E}
variable {p : AddChar s.G ℂ} {v q : Plane} {i j : s.G} {c b : Coeff s.G ι}

def stressBound (J : ℝ) := 2*fieldBound J * (2*J*fieldBound J)

lemma stress_pos (hj : 0 < J) : 0 < stressBound J := by
  have := field_pos hj
  unfold stressBound; positivity

lemma stress_limit (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (i : s.G) (hc : size s J c (magnitude J)) : ‖stress s J B c i‖ ≤ stressBound J := by
  have hj := m.atoms.grid.jpos
  have hh := field_pos hj
  exact (bracket_norm ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    ((norm_star _).le.trans (potential_bound m ha hc i)) zero_le_two)
    (current_bound m ha hc i) (norm_nonneg _) (by positivity))

lemma stress_quad (s : Source) (J : ℝ) (B : ι → s.G → Op s.E) (i : s.G) :
    quadratic (fun c => stress s J B c i) := by
  simpa only [one_smul,stress,diamag,current] using quadratic.commutator (U:=fun c => potential s J B c i)
    (V':=fun c => current s J B c i) 1 (fun _ _ => potential_add ..) (fun _ _ => potential_smul ..)
    (fun _ _ => current_add ..) (fun _ _ => current_smul ..)

lemma stress_change (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (ht' : 4*t*J ≤ 1) (hp : p ∈ mesh s.d (t • v) δ) (hδ : δ ≤ t^2) (i : s.G) :
    |energy (stress s J B (exactShift s J ρ (t • v) p) i) s.Ω -
      t^2 * energy (stress s J B (dipole s.d ρ v) i) s.Ω| ≤
        4*stressBound J*(t^3 + mark s J i + mark s J i) := by
  have h := (stress_quad s J B i).compare m.atoms.grid hρ hv ht ht' hp hδ i i
    (stress_pos m.atoms.grid.jpos).le (fun _ h => stress_limit m ha i h)
    (by simp [stress,diamag,potential,spread,bracket]) (by
      intro hi _ a
      simp only [stress,potential_add,potential_fringe _ _ _ _ hi,add_zero])
  simpa only [energy,sub_apply,smul_apply,inner_sub_right,inner_smul_right,Complex.sub_re,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul] using energy_abs h m.unit

lemma contact_bound (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hc : size s J c (magnitude J)) : |contact s J B c| ≤ stressBound J := by
  rw [contact,abs_div,abs_of_pos (vol_pos _),div_le_iff₀ (vol_pos s.G),mul_comm]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (stressBound J)
    fun i _ => energy_abs (stress_limit m ha i hc) m.unit).trans_eq
      (by rw [nsmul_eq_mul,Finset.card_univ,vol]))

def relative (s : Source) (J t : ℝ) := t^3 + 2*((s.edge J).card / vol s.G)

lemma contact_change (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (ht' : 4*t*J ≤ 1) (hp : p ∈ mesh s.d (t • v) δ) (hδ : δ ≤ t^2) :
    |energy (diamag s.K (four p (cell s (t • v) ρ B))) s.Ω -
      t^2 * contact s J B (dipole s.d ρ v)| ≤ 4*stressBound J*relative s J t := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    stress_change m ha hρ hv ht ht' hp hδ i
  rw [stress_eq m,contact,contact,← mul_div_assoc,← sub_div,Finset.mul_sum,
    ← Finset.sum_sub_distrib,abs_div,abs_of_pos (vol_pos _)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans h)
    (vol_pos _).le).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,mark_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,← vol,relative]
  have hv := vol_pos s.G
  field_simp
  ring

end Ward

end Holsm
