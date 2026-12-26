module

public import Holsm.Enclosed

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}
variable {D T u v α M ε : ℝ}
variable {C : ℝ}

def rowCost (J T C B : ℝ) :=
  B^2*(C^2*farCost J) + B^2*(1+rate J 32)^4 * 24 + (2*(4*B)*(4*B))*(1+jetReach J T)^4

lemma rowCost_pos (hj : 0 < J) (ht : 0 < T) (hc : 0 < C) {B : ℝ} (hb : 0 < B) :
    0 < rowCost J T C B := by
  have hv := rate_pos hj 32
  have hh := reach_one hj ht
  unfold rowCost farCost
  positivity

lemma Micro.packet_pair (m : Micro d h n J) (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (ht : 0 < T) (hc : 0 < C) (hj : timeBound jet T C 0)
    (w : Band ε) (x y : G) :
    ‖bracket (packetOp m.bulk_star d n r α w x) (star (packetOp m.bulk_star d n r α w y))‖ ≤
      rowCost J T C w.C * tail r (sep d x y) := by
  have hp := hr.1
  have hu := w.fast.1
  have hv := m.grid.jpos
  have hd := sep_nn d x y
  have hq := (tail_pos hp hd).le
  have he := packet_herm m r x
  have hf := packet_herm m r y
  rcases le_total (jetReach J T) (r*sep d x y) with hk|hk
  · refine (selected_pair m.bulk_star hr ha w he hf hc hj (reach_nonneg hv hp hd)
      (show 0 ≤ farCost J*tail r (sep d x y) by unfold farCost; positivity)
      (fun u h₁ v h₂ => m.bundles_far ht hr hk h₁ h₂)).trans ?_
    rw [rowCost,add_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have ha' := mul_le_mul_of_nonneg_left (reach_tail hv hp hd)
      (show 0 ≤ 24*w.C^2 by positivity)
    linear_combination ha'
  · refine (bracket_norm ..).trans ?_
    have hi := selected_norm m.bulk_star r α w he
    have hl := (norm_star _).le.trans (selected_norm m.bulk_star r α w hf)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hi zero_le_two) hl (norm_nonneg _)
      (by positivity)).trans ?_
    rw [rowCost,add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by unfold farCost; positivity))
    rw [tail,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have h1 := reach_one hv ht
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hk) _) (by positivity)

def packetRow (J T C B : ℝ) := rowCost J T C B * (98*J)

lemma Micro.packet_row (m : Micro d h n J) (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (ht : 0 < T) (hc : 0 < C) (hj : timeBound jet T C 0) (w : Band ε) :
    rowBound (packetOp m.bulk_star d n r α w) (packetRow J T C w.C / r^2) := by
  intro x
  have hb := rowCost_pos m.grid.jpos ht hc w.fast.1
  refine (Finset.sum_le_sum fun y _ => m.packet_pair hr ha ht hc hj w x y).trans ?_
  rw [← Finset.mul_sum,packetRow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sum_tail m.grid x hr.1 hr.2) hb.le

end Holsm
