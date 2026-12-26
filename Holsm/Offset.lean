module

public import Holsm.Fringe

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J r : ℝ}
variable {s : Source} {z : κ → s.G} {B : ι → s.G → Op s.E}

def offsetLoss (s : Source) (ρ : ι → Plane) (z : κ → s.G) (w : ι → κ → ℝ)
    (B : ι → s.G → Op s.E) (q : Plane) (p : AddChar s.G ℂ) :=
  ∑ a, (orbitPhase q (ρ a)-symbolAt p z w a) • four p (mask s B a)

lemma offset_identity (s : Source) (ρ : ι → Plane) (z : κ → s.G) (w : ι → κ → ℝ)
    (B : ι → s.G → Op s.E) (q : Plane) (p : AddChar s.G ℂ) :
    physicalMode q p ρ (mask s B)-four p s.probe =
    offsetLoss s ρ z w B q p - four p (fringe s z w B) := by
  have hh : four p (fringe s z w B) = four p s.probe - four p (weave z w (mask s B)) := by
    simp only [fringe,four,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]
  rw [hh,four_weave]
  simp only [physicalMode,offsetLoss,sub_smul,Finset.sum_sub_distrib]
  abel

def offsetCost (J : ℝ) := J^2*phaseRate J^2*(fCost J+1)

lemma Decorated.offset_bound (m : Realized s J) (a : Decorated s ρ z w B J) (r : ℝ)
    {q : Plane} {δ : ℝ} (ht : 2*‖q‖*J ≤ 1) (hd : δ ≤ ‖q‖^2)
    (he : 2*vol s.G*(J*(J*‖s.K s.Ω‖)) ≤ ((mesh s.d q δ).card:ℝ)) :
    let S := mesh s.d q δ
    ∑ p ∈ S, response m.pos.1 r (offsetLoss s ρ z w B q p) s.Ω ≤
      S.card * (offsetCost J * ‖q‖^4) := by
  let S := mesh s.d q δ
  let R := fun p a => response m.pos.1 r (four p (mask s B a)) s.Ω
  let L := phaseRate J*‖q‖^2
  have hj := m.micro.grid.jpos
  have hp : 0 ≤ fCost J := by unfold fCost; positivity
  have hh (p) (h : p ∈ S) : response m.pos.1 r (offsetLoss s ρ z w B q p) s.Ω ≤
      J * (L^2 * ∑ j, R p j) := by
    obtain ⟨u,hu,he⟩ := mesh_iff.mp h
    have hm := mesh_iff.mpr (show ∃ u, matchesAt s.d p u ∧ ‖u-q‖ ≤ ‖q‖^2 from
      ⟨u,hu,he.trans hd⟩)
    refine (response_sum m.pos r _ _ _).trans ?_
    conv_rhs => rhs; rw [Finset.mul_sum]
    exact mul_le_mul a.stencil.atoms (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (a.stencil.estimate ht hm j) 2)
        (response_nn m.pos _ _ _))) (Finset.sum_nonneg (fun _ _ =>
          mul_nonneg (sq_nonneg _) (response_nn m.pos _ _ _))) hj.le
  have hm (j : ι) (_ : j ∈ (Finset.univ : Finset ι)) :
      ∑ p ∈ S, R p j ≤ S.card*(fCost J+1) :=
    ((a.localProbe j).mass_average m r S).trans
      ((add_le_add le_rfl he).trans_eq (by unfold S; ring))
  refine (Finset.sum_le_sum hh).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm]
  have ha : ∑ j, ∑ p ∈ S, R p j ≤ J*(S.card*(fCost J+1)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hm).trans ?_
    rw [nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_of_nonneg_right a.stencil.atoms (by positivity)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (sq_nonneg L)) hj.le).trans_eq
    (by unfold L offsetCost S; ring)

lemma Decorated.discrepancy (m : Realized s J) (a : Decorated s ρ z w B J)
    (hr : r ∈ Ioc (0:ℝ) 1) {q : Plane} {δ : ℝ} (ht : 2*‖q‖*J ≤ 1) (hd : δ ≤ ‖q‖^2)
    (he : 2*vol s.G*(J*(J*‖s.K s.Ω‖)) ≤ ((mesh s.d q δ).card:ℝ)) :
    let S := mesh s.d q δ
    ∑ p ∈ S, response m.pos.1 r (physicalMode q p ρ (mask s B)-four p s.probe) s.Ω ≤
      2*(S.card * (offsetCost J * ‖q‖^4)) + 2*((s.edge J).card*fringeCost J) := by
  let S := mesh s.d q δ
  simp only [offset_identity s ρ z w B q]
  refine (Finset.sum_le_sum (s:=S) (fun p _ => response_sub m.pos r
    (offsetLoss s ρ z w B q p) (four p (fringe s z w B)) s.Ω)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (a.offset_bound m r ht hd he) zero_le_two)
    (mul_le_mul_of_nonneg_left (a.fringe_sum m hr S) zero_le_two)

end Holsm
