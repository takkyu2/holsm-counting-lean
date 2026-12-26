module

public import Holsm.RegionBlock

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

lemma phi_mult {H : Op E} (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H)
    {f : ℝ → ℂ} (hf : finiteTime f) (A : Op E) (r : ℝ) :
    φ (mult h f r A) = mult (h.map φ) f r (φ A) := by
  obtain ⟨T,C,_,_,hf⟩ := hf
  have he (u : ℝ) : ‖φ (evolve (Complex.I • H) A (u/r)) -
      evolve (Complex.I • φ H) (φ A) (u/r)‖ ≤ 0 := by rw [phi_evo φ h,sub_self,norm_zero]
  have hh := hf.pair h (h.map φ) A (φ A) r φ.toAlgHom.toLinearMap LinearMap.id
    (M:=0) (N:=0) le_rfl le_rfl (fun u _ => he u) he
  rw [mul_zero,zero_mul,add_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

variable {G : Type}

lemma phi_local {H : Op E} (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H)
    {g : ℝ → ℝ} (hf : finiteTime (fun z => (g z:ℂ))) (A : G → Op E) (r : ℝ) (i j : G) :
    φ (localCorr h g r A i j) = localCorr (h.map φ) g r (φ ∘ A) i j := by
  simp only [localCorr,bracket,map_smul,map_sub,map_mul,map_star,phi_mult φ h hf,
    Function.comp_apply]

namespace RegionBlock

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {ι : Type} [Fintype ι]
variable {p : RegionBlock F ι} {v : F} {J : ℝ}

open Classical in
def bare (p : RegionBlock F ι) (ρ : ι → Plane) (q : Plane) (i : p.G) :=
  ∑ a, orbitPhase q (ρ a) • (if i ∈ p.inside then p.B a i else 0)

open Classical in
def localHam (p : RegionBlock F ι) (j : p.G) (R : ℝ) :=
  ∑ k, if k ∈ patch p.d j R then p.h k else 0

lemma Admissible.localHerm (m : Admissible p v J) (j : p.G) (R : ℝ) :
    IsSelfAdjoint (p.localHam j R) := by
  classical
  change star _ = _
  simp [localHam,star_sum,m.atoms.herm]

lemma Admissible.patch_image (m : Admissible p v J) (j : p.G) (R : ℝ) :
    p.action v (p.localHam j R) = fragmentH m.src j R := by
  classical
  rw [localHam,map_sum,fragmentH,bulk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_ite (p.action v),map_zero]
  rfl

lemma Admissible.bare_image (m : Admissible p v J) (ρ : ι → Plane) (q : Plane) :
    p.action v ∘ p.bare ρ q = cell m.src q ρ (p.charges v) := by
  classical
  funext i
  simp only [Function.comp_apply,bare,map_sum,map_smul,apply_ite (p.action v),map_zero]
  rfl

lemma Admissible.matrix (m : Admissible p v J) (X : Op p.E) :
    ⟪m.src.Ω,p.action v X m.src.Ω⟫_ℂ = ⟪v,p.π X v⟫_ℂ := by
  change ⟪(Region.point p.π v 1:F),(Region.rep p.π v X (Region.point p.π v 1):F)⟫_ℂ = _
  rw [Region.rep_coe,Region.point_coe,map_one]
  rfl

end RegionBlock

end Holsm
