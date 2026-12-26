module

public import Holsm.LocalCone
public import Holsm.Evolution

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

variable {d : G → Plane} {h n : G → Op E} {J R D t : ℝ} {A B : Op E} {x : G}

lemma Micro.n_cone (m : Micro d h n J) (hb : ‖B‖ ≤ J) (he : 0 < D → Commute (n x) B)
    (hf : ∀ i, sep d x i < D → Commute (h i) B) (hr : 0 < R) (t : ℝ) :
    ‖bracket (n x) (evolve (Complex.I • bulk h) B t)‖ ≤
      2*J^2*exp (rate J R * |t| - R*D) :=
  symm_cone m (m.charge x) (m.amount x) hb (fun i hi =>
    (m.off i x (by rwa [m.grid.sep_symm])).symm) he hf hr t

lemma Micro.nn_cone (m : Micro d h n J) (hr : 0 < R) (t : ℝ) (x y : G) :
    ‖bracket (n x) (evolve (Complex.I • bulk h) (n y) t)‖ ≤
      2*J^2*exp (rate J R * |t| - R*(sep d x y-J)) := by
  exact m.n_cone (m.amount _) (fun _ => m.abelian _ _) (fun i hi =>
    m.off i y (by linarith [m.grid.tri x i y])) hr t

lemma Micro.wall (m : Micro d h n J) {W : Op E} (hw : ‖W‖ ≤ J*side G)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ i, sep d x i ≤ L → Commute W (h i) ∧ Commute W (n i))
    (hr : 0 < R) (t : ℝ) :
    ‖bracket W (evolve (Complex.I • bulk h) (n x) t)‖ ≤
      side G * (2*J^2*exp (rate J R * |t| - R*L)) := by
  have hl := side_pos G
  have hw' : ‖(side G)⁻¹ • W‖ ≤ J := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hl,mul_comm]
    exact hw
  have hh := m.n_cone hw' (x:=x) (D:=L)
    (fun _ => ((hf x (by rwa [m.grid.sep_self])).2.symm).smul_right _)
    (fun i hi => ((hf i hi.le).1.symm).smul_right _) hr (-t)
  rw [abs_neg] at hh
  rw [bracket_flip,switch_time m.bulk_star]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hl.le)
  simp only [bracket,evolve,mul_smul_comm,smul_mul_assoc,← smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hl.le),mul_inv_cancel_left₀ hl.ne',le_refl]

lemma Micro.wall_diff (m : Micro d h n J) {K W Z : Op E} (hk : star K = K)
    (hc : K = bulk h + Z + W) (hz : ∀ i, Commute Z (h i) ∧ Commute Z (n i))
    (hw : ‖W‖ ≤ J*side G)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ i, sep d x i ≤ L → Commute W (h i) ∧ Commute W (n i))
    (hr : 0 < R) (t : ℝ) :
    ‖evolve (Complex.I • K) (n x) t - evolve (Complex.I • bulk h) (n x) t‖ ≤
      side G * (2*J^2*exp (rate J R * |t| - R*L)) * |t| := by
  have hz' : Commute Z (Complex.I • bulk h) :=
    (Commute.sum_right _ _ _ (fun i _ => (hz i).1)).smul_right _
  apply change_generator hk
  intro s hs
  let Y := evolve (Complex.I • bulk h) (n x) s
  have hY : Commute Z Y := by
    change Z * evolve _ _ _ = evolve _ _ _ * Z
    rw [evo_comm hz',evo_comm' hz',(hz x).2.eq]
  have he : bracket (bulk h-K) Y = -bracket W Y := by
    rw [hc,bracket,bracket]
    have he : Z*Y - Y*Z = 0 := sub_eq_zero.mpr hY.eq
    calc
      _ = -(W*Y - Y*W) - (Z*Y-Y*Z) := by noncomm_ring
      _ = _ := by rw [he,sub_zero]
  rw [he,norm_neg]
  refine (m.wall hw hL hf hr s).trans ?_
  have hh := rate_pos m.grid.jpos R
  have hl := side_pos G
  gcongr

end Holsm
