module

public import Holsm.KernelMap

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {H : Op E} {K : Op F} {d : G → Plane} {J : ℝ}

open Ward

lemma meter_map (φ : Op E →⋆ₐ[ℂ] Op F) (h : IsSelfAdjoint H)
    (k : IsSelfAdjoint K) (he : φ H = K) (D U A : Op E) (r : ℝ) :
    φ (meter h D U A r) = meter k (φ D) (φ U) (φ A) r := by
  subst K
  simp only [meter,bracket,map_sub,map_smul,map_mul,map_star,Ward.transport]

def anchored (d : G → Plane) (h : G → Op E) (hh : ∀ i, star (h i) = h i)
    (X : G → Op E) (R r : ℝ) (j : G) :=
  meter (fragment_herm d hh j R) (diamag (h j) (X j))
    (∑ i ∈ patch d j R, bracket (h i) (X i)) (bracket (h j) (X j)) r

lemma anchored_zero (d : G → Plane) (h : G → Op E) (hh : ∀ i, star (h i) = h i)
    (X : G → Op E) (R r : ℝ) {j : G} (he : X j = 0) :
    anchored d h hh X R r j = 0 := by
  simp [anchored,meter,diamag,he,bracket,mult]

omit [FiniteDimensional ℂ E] in
lemma fragment_eq (d : G → Plane) (h : G → Op E) (j : G) (R : ℝ) :
    fragmentOf d h j R = ∑ i ∈ patch d j R, h i := by
  rw [fragmentOf,← Finset.sum_filter]
  simp

lemma actual_zero (d : G → Plane) (L : G → G → ℂ) :
    actual d L 0 = (∑ j, ∑ i, (L i j).re) / vol G := by
  simp only [actual,waves,wave,pairing,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,
    Complex.ofReal_zero,Complex.exp_zero,one_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    Complex.re_sum]
  rw [Finset.sum_comm,div_eq_inv_mul]

omit [AddCommGroup G] [Fintype G] in
lemma meter_value (h : IsSelfAdjoint H) (ω : Op E →ₗ[ℂ] ℂ) (D : Op E)
    (L : G → Op E) (j : G) (S : Finset G) (r : ℝ) :
    (ω (meter h D (∑ i ∈ S, L i) (L j) r)).re =
      (ω D).re - (∑ i ∈ S, (ω (localCorr h kernel r L i j)).re) / r^2 := by
  have he : (r:ℂ) • bracket (star (∑ i ∈ S, L i)) (mult h (fun z => (kernel z:ℂ)) r (L j)) =
      ∑ i ∈ S, localCorr h kernel r L i j := by
    simp only [localCorr,bracket,star_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      Finset.smul_sum]
  rw [meter,he,map_sub,map_smul,map_sum,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.re_sum,div_eq_inv_mul]

lemma kubo_mean {ι : Type} [Fintype ι] (hg : Grid d J) (h : G → Op E)
    (hh : ∀ j, star (h j) = h j) (B : ι → G → Op E) (D : Finset G)
    (M : ℝ) (ρ : ι → Plane) (ω : Op E →ₗ[ℂ] ℂ) (R r : ℝ) (v : Plane) :
    kubo d h hh B D M ρ ω R r v =
      (∑ j, (ω (anchored d h hh (polarization d B D M ρ v) R r j)).re) / vol G := by
  let X := polarization d B D M ρ v
  let L := fun i => bracket (h i) (X i)
  let f := fun i j => ω (localCorr (fragment_herm d hh j R) kernel r L i j)
  let Y := fun i j => if sep d i j ≤ R then f i j else 0
  have hd (j : G) : ∑ i, (Y i j).re = ∑ i ∈ patch d j R, (f i j).re := by
    rw [patch,Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp only [Y,hg.sep_symm i j]; split <;> rfl
  have hv (j : G) : (ω (anchored d h hh X R r j)).re =
      (ω (diamag (h j) (X j))).re - (∑ i, (Y i j).re)/r^2 := by
    rw [hd]
    exact meter_value _ _ _ L _ _ _
  change (∑ j, (ω (diamag (h j) (X j))).re) / vol G - actual d Y 0 / r^2 =
    (∑ j, (ω (anchored d h hh X R r j)).re) / vol G
  simp only [hv,Finset.sum_sub_distrib,← Finset.sum_div,actual_zero]
  ring

end Spin

end Holsm
