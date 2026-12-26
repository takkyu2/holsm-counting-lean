module

public import Holsm.Medium
public import Holsm.Whole

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma shift_norm {H : Op E} (h : IsSelfAdjoint H) : PositiveH (H + (‖H‖:ℂ) • 1) := by
  refine ⟨by change star _ = _; simp [h.star_eq],fun x => ?_⟩
  have he : H + (‖H‖:ℂ) • 1 = diag h (fun e => (e:ℂ)+‖H‖) := by
    rw [diag_add,diag_self,diag_const]
  rw [he,diag_energy,spect]
  apply Finset.sum_nonneg
  intro i _
  simp only [Complex.add_re,Complex.ofReal_re]
  exact mul_nonneg (by linarith [(abs_le.mp (ev_abs h i)).1]) (sq_nonneg _)

namespace RegionBlock

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι] {J : ℝ}

variable (p : RegionBlock F ι) (v : F)

/-- Local tests do not use a wall Hamiltonian or a minimizing state.
For localization one may use the uncut periodic sum, shifted by its norm. -/
abbrev periodic : Source where
  G := p.G
  E := p.aux v
  d := p.d
  h := p.action v ∘ p.h
  n := fun x => ∑ a, p.charges v a x
  K := let H := bulk (p.action v ∘ p.h); H + (‖H‖:ℂ) • 1
  Ω := Region.point p.π v 1
  inside := p.inside

lemma uncut : ∃ c : ℝ, (p.periodic v).K = bulk (p.periodic v).h + (c:ℂ) • 1 :=
  ⟨‖bulk (p.periodic v).h‖,rfl⟩

lemma action_orbitals (hm : Orbitals p.d p.h p.B J) :
    Orbitals p.d (p.action v ∘ p.h) (p.charges v) J := by
  let φ := p.action v
  refine ⟨hm.grid,?_,?_,fun i => (phi_norm φ _).trans (hm.bound i),
    fun a i => (phi_norm φ _).trans (hm.amount a i),
    fun i j e => (hm.disjoint i j e).map φ,fun a i j e => (hm.off a i j e).map φ,
    fun a b i j => (hm.abelian a b i j).map φ,?_,?_⟩
  · intro i
    change star (φ (p.h i)) = φ (p.h i)
    rw [← map_star,hm.herm]
  · intro a i
    change star (φ (p.B a i)) = φ (p.B a i)
    rw [← map_star,hm.charge]
  · intro i
    simpa only [map_sum,totalQ,Function.comp_apply,charges,φ] using! (hm.conserve i).map φ
  · have he := congrArg φ hm.integer
    simpa only [map_sum,totalQ,Function.comp_apply,charges,phi_rot,map_one,φ] using he

lemma observe (hm : Orbitals p.d p.h p.B J) (hv : ‖v‖ = 1) :
    Observation (p.periodic v) (p.charges v) J := by
  let s := p.periodic v
  have m := p.action_orbitals v hm
  refine ⟨m,shift_norm ?_,?_,0,(‖bulk s.h‖:ℂ) • 1,by rw [add_zero],by simp,
    fun i => ⟨(Commute.one_left _).smul_left _,fun a => (Commute.one_left _).smul_left _⟩,?_,
    fun i _ j _ => ⟨Commute.zero_left _,fun a => Commute.zero_left _⟩⟩
  · change star _ = _
    rw [bulk,star_sum]
    exact Finset.sum_congr rfl fun i _ => m.herm i
  · change ‖(Region.point p.π v 1:F)‖ = 1
    rw [Region.point_coe,map_one]
    exact hv
  · rw [norm_zero]
    exact mul_nonneg hm.grid.jpos.le (side_pos _).le

lemma uncut_test (hm : Orbitals p.d p.h p.B J) (hv : ‖v‖ = 1) (ρ : ι → Plane) (R r : ℝ) (u : Plane) :
    Ward.kubo p.d p.h hm.herm p.B p.inside J ρ (fun X => ⟪v,p.π X v⟫_ℂ) R r u =
    Ward.inBox (p.observe v hm hv) ρ R r u := by
  refine Ward.kubo_map (p.action v) _ _ hm.herm (p.observe v hm hv).atoms.herm
    p.B p.inside J ρ _ (fun X => ⟪(p.periodic v).Ω,X (p.periodic v).Ω⟫_ℂ) ?_ R r u
  intro X
  change ⟪(Region.point p.π v 1:F),(Region.rep p.π v X (Region.point p.π v 1):F)⟫_ℂ = _
  rw [Region.rep_coe,Region.point_coe,map_one]
  rfl

end RegionBlock

end Holsm
