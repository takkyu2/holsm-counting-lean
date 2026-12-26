module

public import Holsm.Contact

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

variable {F : ℝ → ℝ} {T C : ℝ}

lemma corr_quad (s : Source) (J : ℝ) (B : ι → s.G → Op s.E)
    (h : IsSelfAdjoint s.K) (F : ℝ → ℝ) (r : ℝ) (i j : s.G) :
    quadratic (fun c => localCorr h F r (current s J B c) i j) := by
  let L := multL h (fun z => (F z:ℂ)) r
  exact quadratic.commutator (U:=fun c => current s J B c i)
    (V':=fun c => L (current s J B c j)) r (fun _ _ => current_add ..)
    (fun _ _ => current_smul ..) (fun _ _ => by rw [current_add,map_add])
    (fun _ _ => by rw [current_smul,map_smul])

lemma corr_change (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (ht' : 4*t*J ≤ 1) (hp : p ∈ mesh s.d (t • v) δ) (hδ : δ ≤ t^2)
    (hT : 0 < T) (hC : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) (i j : s.G) :
    ‖localCorr m.pos.1 F r (current s J B (exactShift s J ρ (t • v) p)) i j -
      (t:ℂ)^2 • localCorr m.pos.1 F r (current s J B (dipole s.d ρ v)) i j‖ ≤
        4*LocalDynamics.corrScale (pad J) T C r * Real.exp (-4*sep s.d i j) *
          (t^3 + mark s J i + mark s J j) := by
  have hj := pad_pos m.atoms.grid.jpos
  have hd := LocalDynamics.corrScale_pos hj hT hC hr
  rw [mul_assoc (4:ℝ) (LocalDynamics.corrScale _ _ _ _)]
  refine (corr_quad s J B m.pos.1 F r i j).compare m.atoms.grid hρ hv ht ht' hp hδ i j
    (by positivity) ?_ ?_ ?_
  · intro a h
    exact ((dynamics m ha h).corr_decay hT hC hr hf i j).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sep_nn s.d i j])) hd.le)
  · simp [current,localCorr,potential,spread,bracket]
  · intro hi hj a
    simp only [localCorr,current_add,current_fringe _ _ _ _ hi,current_fringe _ _ _ _ hj,add_zero]

lemma sum_row (hg : Grid s.d J) (ht : 0 < t) :
    ∑ i, ∑ j, Real.exp (-4*sep s.d i j)*(t^3 + mark s J i + mark s J j) ≤
      98*J * vol s.G * relative s J t := by
  let K (i j) := Real.exp (-4*sep s.d i j)
  have hrow (i) : ∑ j, K i j ≤ 98*J := sum_exp hg i
  have hcol (j) : ∑ i, K i j ≤ 98*J := by
    simp only [K,fun i => hg.sep_symm i j]
    exact hrow j
  have h₁ : ∑ i, ∑ j, K i j * (t^3 + mark s J i) ≤
      ∑ i, 98*J*(t^3 + mark s J i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (add_nonneg (by positivity) (mark_nonneg ..))
  have h₂ : ∑ i, ∑ j, K i j * mark s J j ≤ ∑ j, 98*J*mark s J j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j) (mark_nonneg ..)
  simp only [mul_add _ (t^3+_),Finset.sum_add_distrib]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,mark_sum,
    nsmul_eq_mul,Finset.card_univ,← vol,relative]
  have hv := vol_pos s.G
  field_simp
  ring

def variation (J T C r : ℝ) := 4*LocalDynamics.corrScale (pad J) T C r * (98*J)

lemma change (m : Observation s B J) (ha : (Fintype.card ι:ℝ) ≤ J)
    (hρ : ∀ a, ‖ρ a‖ ≤ J) (hv : ‖v‖ = 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (ht' : 4*t*J ≤ 1) (hp : p ∈ mesh s.d (t • v) δ) (hδ : δ ≤ t^2)
    (hT : 0 < T) (hC : 0 < C) (hr : 0 < r)
    (hf : timeBound (fun z => (F z:ℂ)) T C 0) :
    |energy (signed m.pos.1 F r (bracket s.K (four p (cell s (t • v) ρ B)))) s.Ω -
      t^2 * energy (signed m.pos.1 F r (four p (current s J B (dipole s.d ρ v)))) s.Ω| ≤
        variation J T C r * relative s J t := by
  have hj := m.atoms.grid.jpos
  let D := 4*LocalDynamics.corrScale (pad J) T C r
  have hD : 0 < D := mul_pos (by norm_num)
    (LocalDynamics.corrScale_pos (pad_pos hj) hT hC hr)
  let X := current s J B (exactShift s J ρ (t • v) p)
  let Y := current s J B (dipole s.d ρ v)
  have H (i j) :
      ‖p (i-j) * ⟪s.Ω,localCorr m.pos.1 F r X i j s.Ω⟫_ℂ -
        (t:ℂ)^2 * (p (i-j) * ⟪s.Ω,localCorr m.pos.1 F r Y i j s.Ω⟫_ℂ)‖ ≤
        D * (Real.exp (-4*sep s.d i j) * (t^3 + mark s J i + mark s J j)) := by
    rw [mul_left_comm ((t:ℂ)^2),← mul_sub,norm_mul,p.norm_apply,one_mul,
      ← inner_smul_right,← inner_sub_right,← smul_apply,← sub_apply]
    exact ((m.dynamics ha 0 ρ).expect _).trans
      ((corr_change m ha hρ hv ht ht' hp hδ hT hC hr hf i j).trans_eq (mul_assoc ..))
  rw [div_current m,energy,energy,corr_eval,corr_eval,← Complex.re_ofReal_mul,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [mul_left_comm (↑(t^2):ℂ),← mul_sub,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (vol_pos _).le,inv_mul_le_iff₀ (vol_pos _),Complex.ofReal_pow]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le ..).trans
    (Finset.sum_le_sum fun j _ => H i j)).trans ?_)
  simp only [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_row m.atoms.grid ht.1) hD.le).trans_eq
    (by unfold variation D; ring)

end Ward

end Holsm
