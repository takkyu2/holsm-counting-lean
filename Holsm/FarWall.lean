module

public import Holsm.Enclosed

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Real

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}
variable {D T u v α M ε : ℝ}

def wallCost (J T : ℝ) := 16*J^2*(J*(2*J^2)*(1+T))

lemma Micro.bundle_diff (m : Micro d h n J) {K Z W : Op E} (hk : IsSelfAdjoint K)
    (he : K = bulk h + Z + W) (hz : ∀ i, Commute Z (h i) ∧ Commute Z (n i))
    (hw : ‖W‖ ≤ J*side G) (ht : 0 < T) (hr : r ∈ Ioc (0:ℝ) 1)
    (hs : side G = J*D) (hd : jetReach J T ≤ r*D)
    (hf : ∀ i, sep d x i ≤ 2*D → Commute W (h i) ∧ Commute W (n i))
    (hu : |u| ≤ (reachTime J r D+T)/r) :
    ‖evolve (Complex.I • bulk h) (bundle d r n x) u -
      evolve (Complex.I • K) (bundle d r n x) u‖ ≤ wallCost J T * tail r D := by
  have hp := hr.1
  have hj := m.grid.jpos
  have h₁ := (reach_width hj ht hr hd).1
  have h₀ := (by positivity : 0 ≤ 1/r).trans h₁
  obtain ⟨hc,hb⟩ := reach_est hj ht hr hd hu
  have hh (i : G) (hi : sep d x i ≤ 1/r) :
      ‖(evoL (bulk h) u - evoL K u) (n i)‖ ≤ J*D * (2*J^2*exp (-8*D)) * ((1+T)*D) := by
    change ‖evolve (Complex.I • bulk h) (n i) u - evolve (Complex.I • K) (n i) u‖ ≤ _
    rw [norm_sub_rev]
    refine (m.wall_diff (x:=i) hk.star_eq he hz hw h₀
      (fun j h' => hf j (by linarith [m.grid.tri x i j])) (by norm_num : 0 < (32:ℝ)) u).trans ?_
    rw [hs]
    gcongr
    linarith
  refine (bundle_action (n:=n) m.grid hr h₁ _ (by positivity) hh).trans ?_
  exact le_trans (le_of_eq (show 16*J^2*D^2*(J*D*(2*J^2*exp (-8*D))*((1+T)*D)) =
    wallCost J T * (D^4*exp (-8*D)) by unfold wallCost; ring))
    (mul_le_mul_of_nonneg_left (reach_exp hr h₀) (by unfold wallCost; positivity))

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {K W Z : Op F} {C : ℝ}

def wallError (J T C B : ℝ) :=
  B*(C*wallCost J T) + B*(1+rate J 32)^4 * 4

lemma wallError_pos (hj : 0 < J) (ht : 0 < T) (hc : 0 < C) {B : ℝ} (hb : 0 < B) :
    0 < wallError J T C B := by
  unfold wallError wallCost
  positivity

lemma phi_bundle (φ : Op E →⋆ₐ[ℂ] Op F) (r : ℝ) (x : G) :
    φ (bundle d r n x) = bundle d r (φ ∘ n) x := by
  simp only [bundle,collect,map_sum,map_smul,Function.comp_apply]

lemma Micro.packet_diff (m : Micro d h n J) (φ : Op E →⋆ₐ[ℂ] Op F)
    (hk : IsSelfAdjoint K) (he : K = φ (bulk h) + Z + W)
    (hz : ∀ A, Commute Z (φ A)) (hw : ‖W‖ ≤ J*side G)
    (ht : 0 < T) (hc : 0 < C) (hj : timeBound jet T C 0) (w : Band ε)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : α ∈ Ioc (0:ℝ) 1)
    (hd : jetReach J T ≤ r*(side G/J))
    (hf : ∀ i, sep d x i ≤ 2*(side G/J) → Commute W (φ (h i)) ∧ Commute W (φ (n i))) :
    ‖φ (packetOp m.bulk_star d n r α w x) - selectedBand hk r α w (φ (bundle d r n x))‖ ≤
      wallError J T C w.C * tail r (side G/J) := by
  have hp := hr.1
  have hv := m.grid.jpos
  have hl := side_pos G
  have hq := packet_herm m r x
  have hm := m.map φ
  have hd' := (by positivity : 0 ≤ side G/J)
  have he' : K = bulk (φ ∘ h) + Z + W := by simpa only [bulk,map_sum,Function.comp_apply] using he
  have lt := tail_pos hp hd'
  have hh (u : ℝ) (hu : |u| ≤ (reachTime J r (side G/J)+T)/r) :
      ‖φ (evolve (Complex.I • bulk h) (bundle d r n x) u) -
        evolve (Complex.I • K) (φ (bundle d r n x)) u‖ ≤ wallCost J T * tail r (side G/J) := by
    rw [phi_evo φ m.bulk_star,phi_bundle]
    have hb : φ (bulk h) = bulk (φ ∘ h) := by simp [bulk]
    rw [hb]
    exact hm.bundle_diff hk he' (fun _ => ⟨hz _,hz _⟩) hw ht hr
      (by rw [mul_div_cancel₀ _ hv.ne']) hd hf hu
  refine (selected_diff φ m.bulk_star hk hr ha w hq (hq.map φ) hc hj
    (reach_nonneg hv hp hd') (by unfold wallCost; positivity) hh).trans ?_
  have hC := w.fast.1
  have ha' := mul_le_mul_of_nonneg_left (reach_tail hv hp hd') (show 0 ≤ 4*w.C by positivity)
  unfold wallError
  linear_combination ha'

end Holsm
