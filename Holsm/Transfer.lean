module

public import Holsm.Flow

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {τ h n : G → Op E} {J L : ℝ} {N : ℤ} {nb : G → Finset G}
  {p : AddChar G ℂ} {s : G → ℝ} {z : G}
variable {P : Op E} {b g t T r : ℝ} {k : ℕ}

lemma flow_nonneg (hJ : 0 < J) (L : ℝ) {V : ℝ} (hv : 0 ≤ V) (hT : 0 < T) (k : ℕ) :
    0 ≤ flowError J V L T k := by
  unfold flowError tailBound
  positivity

omit [AddCommGroup G] in
lemma energy_top (hc : Cut (∑ i, h i) P b g) {D : ℝ} (hn : ‖∑ i, h i‖ ≤ D) (hp : P ≠ 1) :
    b+g ≤ D := by
  obtain ⟨x,hx⟩ : ∃ x, P x ≠ x := by
    by_contra! hh
    exact hp (ContinuousLinearMap.ext hh)
  have hy : 0 < ‖x-P x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
  have hh := hc.high_norm (x:=x-P x) (by rw [map_sub,pfix hc.proj,sub_self])
  exact le_of_mul_le_mul_right (hh.trans (((∑ i, h i) : Op E).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_right hn hy.le))) hy

namespace LocalTerms

variable (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s) (hl : 64*J ≤ L)
    (hc : Cut (∑ i, h i) P b g) (hT : 0 < T) (hg : 4 ≤ T*g)
include a w hl hc hT hg

lemma flux_short (hz : s z ≤ L/32) (k : ℕ) (ht : t ∈ Icc 0 (2*Real.pi)) :
    ‖bracket (moved (flux h n L s T k t) P) (τ z)‖ ≤
      2*flowError J (Fintype.card G) L T k := by
  have hL : 0 < L := by linarith [a.pos]
  have hu : s z ∈ Icc 0 (L/32) := ⟨(w.box z).1,hz⟩
  have ho : (0:ℝ) ∈ Icc 0 (L/32) := ⟨le_rfl,by positivity⟩
  let R := rot (ramp n L s) t
  let D := rot (seamQ n s (s z)) t
  let V := sideU h n L s T k (s z) t
  have he : τ z * flux h n L s T k t =
      phaseFactor N L (s z) t • ((R * (D * V)) * τ z) := by
    rw [flux,← mul_assoc,ramp_exp a w hL,smul_mul_assoc,mul_assoc _ (τ z),
      a.sides_cov w hl hz]
    simp only [R,D,V,mul_assoc]
  have hr : R ∈ unitary (Op E) := rot_mem (a.ramp_star L s) _
  have he' : D * rot (SCharge n L s (s z)) t = rot (SCharge n L s 0) t := by
    rw [← strip_shift w n hu hL]
    exact (rot_add (a.q_pair ..) t).symm
  rw [moved_translate (a.reps.unit z) (hc.preserves (a.reps.unit z) (a.transH z))
    (factor_norm ..) he,flux,motion_left hr]
  exact two_ends (a.other_unit ..) (rot_mem (onSet_star a.hermQ _) _)
    (a.sides_comm w hl ho T k t) (a.sides_comm w hl hu T k t) (a.edge_comm w hl hu T k t)
    he' (a.pair_motion w hl hc hT hg hu k ht) (a.pair_motion w hl hc hT hg ho k ht)

lemma flux_all (k : ℕ) (ht : t ∈ Icc 0 (2*Real.pi)) (i : G) :
    ‖bracket (moved (flux h n L s T k t) P) (τ i)‖ ≤
      (Fintype.card G : ℝ) * (2*flowError J (Fintype.card G) L T k) := by
  let B := moved (flux h n L s T k t) P
  let ε := 2*flowError J (Fintype.card G) L T k
  have hi (l : List G) (hw : ∀ z ∈ l, s z ≤ L/32) :
      ‖bracket B (τ l.sum)‖ ≤ l.length*ε := by
    induction l with
    | nil => simp [a.reps.zero,bracket]
    | cons z l ih =>
      rw [List.sum_cons,a.reps.add,List.length_cons]
      refine (bracket_product (a.reps.unit _) (a.reps.unit _) _).trans ?_
      refine (add_le_add (a.flux_short w hl hc hT hg (hw z (by simp)) k ht)
        (ih fun j hj => hw _ (List.mem_cons_of_mem _ hj))).trans_eq ?_
      unfold ε
      push_cast
      ring
  obtain ⟨l,rfl,hl',hw⟩ := w.words i
  exact (hi l hw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl')
    (mul_nonneg (by norm_num) (flow_nonneg a.pos L (by positivity) hT k)))

theorem finite_winding [Nontrivial E] (k M : ℕ) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hpath : (Fintype.card G : ℝ)*(2*flowError J (Fintype.card G) L T k) ≤ r/2)
    (hcost : 6*((Fintype.card G : ℝ)*J) * (2*r + M*flowError J (Fintype.card G) L T k) ≤ g/2)
    (hlarge : 4*((Fintype.card G : ℝ)*J) < M*g)
    (q : AddChar G ℂ) : multiplicity τ P q = multiplicity τ P (q+N • p) := by
  have hL : 0 < L := by linarith [a.pos]
  let t := 2*Real.pi
  have ht : 0 ≤ t := by unfold t; positivity
  have hrm (u) := rot_mem (a.ramp_star L s) u
  refine transport (t:=t) (L:=flux h n L s T k) hc a.reps a.transH ht
    ((rot_cont _).mul (rotated_cont ..)) (by simp [flux,sideU])
    (fun v _ => mul_mem (hrm _) (a.side_unit ..)) (hrm (-t))
    (ramp_endpoint a w hL) hr hr' (fun v hv i => (a.flux_all w hl hc hT hg k hv i).trans hpath) ?_ q
  intro y hy hp
  have hu := a.side_unit L s T k t 0
  have he : rot (ramp n L s) (-t) * flux h n L s T k t = sideU h n L s T k 0 t := by
    rw [flux,← rot_star (a.ramp_star L s),scancel (hrm _)]
  rw [he]
  by_cases h1 : P = 1
  · rw [h1]
    change 2*r < ‖sideU h n L s T k 0 t y‖
    rw [uiso hu,hy]
    linarith
  exact no_escape hc a.hnorm (energy_top hc a.hnorm h1) hu (a.other_unit L s T k t)
    (a.sides_comm w hl ⟨le_rfl,by positivity⟩ T k t) (a.separated w hl T k t)
    (a.end_comm w hl hc hT hg k) M (by positivity) hcost hlarge hy hp

end LocalTerms

end Holsm
