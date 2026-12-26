module

public import Holsm.Box
public import Holsm.Zone

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}
variable {H A : Op E} {v : E} {e : ℝ}

lemma Micro.total_integral (m : Micro d h n J) : rot (totalQ n) (2*Real.pi) = 1 := m.integer

omit [AddCommGroup G] in
lemma integral_sum (hn : ∀ i, rot (n i) (2*Real.pi) = 1)
    (hc : ∀ i j, Commute (n i) (n j)) : rot (totalQ n) (2*Real.pi) = 1 := by
  classical
  suffices ∀ M : Finset G, rot (∑ i ∈ M, n i) (2*Real.pi) = 1 from this _
  intro M
  induction M using Finset.induction_on with
  | empty => simp [rot]
  | @insert i M hi ih =>
    rw [Finset.sum_insert hi,rot_add (Commute.sum_right _ _ _ (fun j _ => hc i j)),
      hn,ih,one_mul]

lemma Micro.total_bundle (m : Micro d h n J) (r : ℝ) (x : G) :
    Commute (totalQ n) (bundle d r n x) :=
  Commute.sum_right _ _ _ fun i _ => (Commute.sum_left _ _ _ fun j _ =>
    m.abelian j i).smul_right _

lemma integral_ev (hq : rot Q (2*Real.pi) = 1) (hv : v ≠ 0)
    (he : Q v = (e:ℂ) • v) : ∃ N : ℤ, e = N := by
  have hp : phase e (2*Real.pi) = 1 := by
    have hh : (phase e (2*Real.pi) - 1) • v = 0 := by
      rw [sub_smul,← rot_eig he,hq,one_smul,one_apply_eq_self,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hv)
  obtain ⟨N,hn⟩ := Complex.exp_eq_one_iff.mp hp
  refine ⟨N,?_⟩
  have hh : (2:ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply Complex.ofReal_injective
  push_cast
  apply mul_right_cancel₀ hh
  push_cast at hn
  exact (mul_assoc ..).symm.trans hn

omit [FiniteDimensional ℂ E] in
lemma sector_iff {N : ℤ} : v ∈ sector Q N ↔ Q v = (N:ℂ) • v :=
  Module.End.mem_eigenspace_iff

omit [FiniteDimensional ℂ E] in
lemma sector_map {N : ℤ} (hc : Commute Q A) (hv : v ∈ sector Q N) :
    A v ∈ sector Q N := by
  rw [sector_iff,← eval_mul,hc.eq,eval_mul,sector_iff.mp hv,map_smul]

lemma one_level (hq : IsSelfAdjoint Q) (e : ℝ) (v : E) :
    Q (proj hq {e} v) = (e:ℂ) • proj hq {e} v := by
  have hh : levels Q {e} ≤ Module.End.eigenspace Q.toLinearMap (e:ℂ) := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨t,ht,hy⟩
    rw [Set.mem_singleton_iff] at ht
    subst t
    exact Module.End.mem_eigenspace_iff.mpr hy
  exact Module.End.mem_eigenspace_iff.mp (hh (proj_mem hq _ _))

lemma common_charge (hq : IsSelfAdjoint Q) (hi : rot Q (2*Real.pi) = 1)
    (hc : Commute Q H) (hv : v ≠ 0) (he : H v = (e:ℂ) • v) :
    ∃ (N : ℤ) (y : E), y ≠ 0 ∧ y ∈ sector Q N ∧ H y = (e:ℂ) • y := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, ⟪basisH hq j,v⟫_ℂ ≠ 0 := by
    by_contra! h
    exact hv (basis_ext hq fun i => by rw [h,inner_zero_right])
  let P := proj hq {ev hq j}
  have hp : P v ≠ 0 := by
    intro hh
    have hh' := congrArg (fun w : E => ⟪basisH hq j,w⟫_ℂ) hh
    exact hj (by simpa [P,proj,diag_inner] using hh')
  have hy := one_level hq (ev hq j) v
  obtain ⟨N,hn⟩ := integral_ev hi hp hy
  refine ⟨N,P v,hp,sector_iff.mpr ?_,?_⟩
  · change Q (P v) = (ev hq j:ℂ) • P v at hy
    rw [hn,Complex.ofReal_intCast] at hy
    exact hy
  have hc' : Commute H P := diag_commute hq hc.symm _
  rw [← eval_mul,hc'.eq,eval_mul,he,map_smul]

lemma Box.Physical.preserve {b : Box} (p : b.Physical J) {ε : ℝ} (r α : ℝ)
    (w : Band ε) (z : b.G) : Commute b.Q (Box.modes p r α w z) :=
  selected_comm p.pos.1 (packet_herm p.micro r z) r α w p.micro.total_comm (p.micro.total_bundle r z)

end Holsm
