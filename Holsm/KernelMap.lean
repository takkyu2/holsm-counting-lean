module

public import Holsm.Electrical
public import Holsm.Observable

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Ward

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

lemma kernel_mult {H : Op E} (h : IsSelfAdjoint H) (r : ℝ) (A : Op E) :
    Tendsto (fun n => mult h (fun z => (approxKernel n z:ℂ)) r A)
      atTop (𝓝 (mult h (fun z => (kernel z:ℂ)) r A)) := by
  unfold mult
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (approx_tendsto (gapAt h r k))).smul tendsto_const_nhds

lemma transport {H : Op E} (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H)
    (A : Op E) (r : ℝ) :
    φ (mult h (fun z => (kernel z:ℂ)) r A) = mult (h.map φ) (fun z => (kernel z:ℂ)) r (φ A) := by
  have hc : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hl := (hc.tendsto _).comp (kernel_mult h r A)
  have he : (fun n => φ (mult h (fun z => (approxKernel n z:ℂ)) r A)) =
      (fun n => mult (h.map φ) (fun z => (approxKernel n z:ℂ)) r (φ A)) :=
    funext fun n => phi_mult φ h (approx_time n) A r
  exact tendsto_nhds_unique (he ▸ (show Tendsto (fun n =>
    φ (mult h (fun z => (approxKernel n z:ℂ)) r A)) atTop _ from hl) :
      Tendsto (fun n => mult (h.map φ) (fun z => (approxKernel n z:ℂ)) r (φ A))
        atTop (𝓝 (φ (mult h (fun z => (kernel z:ℂ)) r A)))) (kernel_mult _ _ _)

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {ι : Type} [Fintype ι]

lemma polarization_map (φ : Op E →⋆ₐ[ℂ] Op F) (d : G → Plane) (B : ι → G → Op E)
    (D : Finset G) (J : ℝ) (ρ : ι → Plane) (v : Plane) (i : G) :
    φ (polarization d B D J ρ v i) = polarization d (fun a => φ ∘ B a) D J ρ v i := by
  classical
  simp only [polarization,spread,map_sum,map_smul,apply_ite φ,map_zero,Function.comp_apply]

lemma fragment_map (φ : Op E →⋆ₐ[ℂ] Op F) (d : G → Plane) (h : G → Op E) (i : G) (R : ℝ) :
    φ (fragmentOf d h i R) = fragmentOf d (φ ∘ h) i R := by
  classical
  simp only [fragmentOf,map_sum,apply_ite φ,map_zero,Function.comp_apply]

lemma kubo_map (φ : Op E →⋆ₐ[ℂ] Op F) (d : G → Plane) (h : G → Op E)
    (hh : ∀ i, star (h i) = h i) (hh' : ∀ i, star ((φ ∘ h) i) = (φ ∘ h) i)
    (B : ι → G → Op E) (D : Finset G) (J : ℝ) (ρ : ι → Plane)
    (ω : Op E → ℂ) (ω' : Op F → ℂ) (he : ∀ X, ω' (φ X) = ω X)
    (R r : ℝ) (v : Plane) :
    kubo d h hh B D J ρ ω R r v =
    kubo d (φ ∘ h) hh' (fun a => φ ∘ B a) D J ρ ω' R r v := by
  let X := polarization d B D J ρ v
  let A (i : G) := bracket (h i) (X i)
  have hc (i j) : φ (localCorr (fragment_herm d hh j R) kernel r A i j) =
      localCorr (fragment_herm d hh' j R) kernel r (φ ∘ A) i j := by
    simp only [localCorr,bracket,map_smul,map_sub,map_mul,map_star,transport,Function.comp_apply]
    have hg (Y : Op F) (hy : IsSelfAdjoint Y) (heq : Y = fragmentOf d (φ ∘ h) j R) :
        mult hy (fun z => (kernel z:ℂ)) r (φ (A j)) =
          mult (fragment_herm d hh' j R) (fun z => (kernel z:ℂ)) r (φ (A j)) := by
      subst Y; rfl
    rw [hg _ _ (fragment_map ..)]
  have ht : φ ∘ A = (fun i => bracket ((φ ∘ h) i)
      (polarization d (fun a => φ ∘ B a) D J ρ v i)) := by
    funext i
    simp only [A,X,bracket,Function.comp_apply,map_sub,map_mul,polarization_map]
  rw [kubo,kubo]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← he]
    simp only [diamag,bracket,map_sub,map_mul,map_star,polarization_map,Function.comp_apply]
  · rw [← ht]
    congr 1
    funext i j
    split
    · rw [← he]
      exact congrArg ω' (hc i j)
    · rfl

end Ward

end Holsm
