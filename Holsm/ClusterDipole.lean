module

public import Holsm.Sample

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {x y : p.G} {z t w : Site} {R : ℝ}
variable {v : Plane}

open Ward

lemma no_interference {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (φ : Op E →⋆ₐ[ℂ] Op F) {X Y : Op F} {Z : Op E}
    (hh : ∀ B, Commute Y (φ B)) (he : X = Y + φ Z) (H : Op E) :
    bracket (φ H) X = φ (bracket H Z) ∧ diamag (φ H) X = φ (diamag H Z) := by
  have hc : bracket (φ H) X = φ (bracket H Z) := by
    rw [he,bracket,bracket,mul_add,add_mul,(hh H).eq,map_sub,map_mul,map_mul]
    abel
  have ht (B) : φ B * star Y = star Y * φ B := by
    have he' := congrArg star (hh (star B)).eq
    rwa [star_mul,star_mul,← map_star,star_star] at he'
  refine ⟨hc,?_⟩
  rw [diamag,hc,he,star_add,bracket,add_mul,mul_add,ht]
  simp only [diamag,bracket,map_sub,map_mul,map_star]
  abel

namespace Room

variable (a : Room A p J)

lemma field_split (hl : J ≤ M) (D : Finset p.G) (v : Plane) (x : p.G)
    {m : ↥A.S → Prop} (hm : ∀ i, m i ↔ x + p.q i ∈ D) :
    ∃ Y, (∀ B, Commute Y (onSites σ (a.cluster x) B)) ∧
      polarization p.d (atom A p) D M A.ρ v x =
        Y + onSites σ (a.cluster x) (field A v m) := by
  let f := a.cluster x
  let S := Finset.univ.image f
  let T := patch p.d x M
  let B (k : p.G) := ∑ i, dipole p.d A.ρ v x k i • (if k ∈ D then atom A p i k else 0)
  have hs : S ⊆ T := by
    intro k hk
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hk
    apply patch_iff.mpr
    change sep p.d x (x+p.q u) ≤ M
    rw [a.grid.sep_symm,sep,add_sub_cancel_left]
    exact (p.shortest.short _).trans ((a.size.support u).trans hl)
  refine ⟨∑ k ∈ T \ S, B k,?_,?_⟩
  · intro X
    apply Commute.sum_left
    intro k hk
    apply Commute.sum_left
    intro i _
    apply Commute.smul_left
    split
    · exact onSites_commute _ _ (fun _ u h => (Finset.mem_sdiff.mp hk).2
        (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,h.symm⟩)) _ _
    · exact Commute.zero_left _
  · have hp : polarization p.d (atom A p) D M A.ρ v x = ∑ k ∈ T, B k := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k ∈ D <;> simp only [B,h,↓reduceIte]
    rw [hp]
    rw [← Finset.sum_sdiff hs,add_right_inj,show S = Finset.univ.image f from rfl,
      Finset.sum_image f.injective.injOn,field,map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hg : p.d (f u-x) = xy u := by
      change p.d (x+p.q u-x) = _
      rw [add_sub_cancel_left,Period.d,disp,a.space.unique p.shortest
        (by linarith [a.size.pos,a.size.support u])]
    have hu : m u ↔ f u ∈ D := hm u
    simp only [B,dipole,hg,map_sum,map_smul,hu,apply_ite,map_zero,point_natural,atom]
    rfl

lemma local_flow (hl : J ≤ M) (D : Finset p.G) (v : Plane) (x : p.G)
    {m : ↥A.S → Prop} (hm : ∀ i, m i ↔ x + p.q i ∈ D) :
    bracket (a.term x) (polarization p.d (atom A p) D M A.ρ v x) =
        onSites σ (a.cluster x) (flow A v m) ∧
    diamag (a.term x) (polarization p.d (atom A p) D M A.ρ v x) =
        onSites σ (a.cluster x) (contactAt A v m) := by
  obtain ⟨_,hh,he⟩ := a.field_split hl D v x hm
  exact no_interference _ hh he A.h

end Room

end Spin

end Holsm
