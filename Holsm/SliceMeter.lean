module

public import Holsm.Meter
public import Holsm.SpinSymmetry

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {W : Submodule ℂ E} {H A B X Y Q : Op E} {N : ℤ}
open Ward

lemma slice_mult (hh : IsSelfAdjoint H) (hc : Commute Q H)
    (N : ℤ) (f : ℝ → ℂ) (r : ℝ) (A : Op E) :
    slice (sector Q N) (mult hh f r A) =
      mult (slice_herm _ hh) f r (slice (sector Q N) A) := by
  let W := sector Q N
  have h := slice_herm W hh
  have he (i) : H ((basisH h i):E) = (ev h i:ℂ) • (basisH h i:E) := by
    rw [← action hc,apply_basis]
    rfl
  apply mult_ext h
  intro i j
  rw [slice_inner,mult_elem hh f r A (he j) (he i),
    mult_elem h f r _ (apply_basis h j) (apply_basis h i),slice_inner]

lemma slice_meter (hh : IsSelfAdjoint H) (hc : Commute Q H)
    (hq : IsSelfAdjoint Q) (hu : Commute Q X) (N : ℤ) (r : ℝ) :
    slice (sector Q N) (meter hh B X A r) =
      meter (slice_herm _ hh) (slice (sector Q N) B)
        (slice (sector Q N) X) (slice (sector Q N) A) r := by
  rw [meter,meter,map_sub,map_smul,map_smul,bracket,map_sub,
    slice_mul _ (commute_adjoint hq hu),
    slice_mul_left _ (show Commute Q (star (star X)) by rwa [star_star]),
    slice_mult hh hc,slice_star]
  rfl

lemma slice_bracket (hx : Commute Q X) (hy : Commute Q Y) (N : ℤ) :
    slice (sector Q N) (bracket X Y) =
      bracket (slice (sector Q N) X) (slice (sector Q N) Y) := by
  rw [bracket,map_sub,slice_mul _ hx,slice_mul _ hy,bracket]

lemma comm_bracket (hx : Commute Q X) (hy : Commute Q Y) : Commute Q (bracket X Y) :=
  (hx.mul_right hy).sub_right (hy.mul_right hx)

lemma slice_contact (hq : IsSelfAdjoint Q) (hh : Commute Q H)
    (hx : Commute Q X) (N : ℤ) :
    slice (sector Q N) (diamag H X) =
      diamag (slice (sector Q N) H) (slice (sector Q N) X) := by
  rw [diamag,slice_bracket (commute_adjoint hq hx) (comm_bracket hh hx),
    slice_bracket hh hx,slice_star,diamag]

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {d : G → Plane} {h Z : G → Op E}

lemma slice_anchor (hq : IsSelfAdjoint Q) (hh : ∀ i, star (h i) = h i)
    (hc : ∀ i, Commute Q (h i)) (hz : ∀ i, Commute Q (Z i))
    (N : ℤ) (R r : ℝ) (j : G) :
    slice (sector Q N) (anchored d h hh Z R r j) =
      anchored d (slice (sector Q N) ∘ h)
        (fun i => (slice_herm _ (show IsSelfAdjoint _ from hh i)).star_eq)
        (slice (sector Q N) ∘ Z) R r j := by
  have hf : Commute Q (fragmentOf d h j R) := by
    rw [fragment_eq]
    exact Commute.sum_right _ _ _ fun i _ => hc i
  let U := ∑ i ∈ patch d j R, bracket (h i) (Z i)
  have hu : Commute Q U := Commute.sum_right _ _ _ fun i _ => comm_bracket (hc i) (hz i)
  let φ := slice (sector Q N)
  have he : φ (fragmentOf d h j R) = fragmentOf d (φ ∘ h) j R := by
    rw [fragment_eq,fragment_eq,map_sum]
    rfl
  have ha (Y) (hy : IsSelfAdjoint Y) (hY : Y = fragmentOf d (φ ∘ h) j R) :
      ∀ D U B, meter hy D U B r = meter (fragment_herm d
        (fun i => (slice_herm _ (show IsSelfAdjoint _ from hh i)).star_eq) j R
        (h:=φ ∘ h)) D U B r := by
    subst Y; intros; rfl
  rw [anchored,anchored,slice_meter _ hf hq hu,ha _ _ he]
  simp only [U,map_sum,slice_contact hq (hc j) (hz j),slice_bracket (hc _) (hz _),
    Function.comp_apply,φ]

variable {ι : Type} [Fintype ι]

omit [FiniteDimensional ℂ E] in
lemma polar_neutral (B : ι → G → Op E) (hb : ∀ a i, Commute Q (B a i)) (J : ℝ)
    (ρ : ι → Plane) (v : Plane) (x : G) :
    Commute Q (polarization d B Finset.univ J ρ v x) := by
  simp only [polarization,spread,Finset.mem_univ,ite_true]
  exact Commute.sum_right _ _ _ fun i _ =>
    Commute.sum_right _ _ _ fun a _ => (hb a i).smul_right _

lemma slice_polar (B : ι → G → Op E) (N : ℤ) (J : ℝ) (ρ : ι → Plane) (v : Plane) :
    slice (sector Q N) ∘ polarization d B Finset.univ J ρ v =
    polarization d (fun a => slice (sector Q N) ∘ B a) Finset.univ J ρ v := by
  funext i
  simp only [polarization,spread,Finset.mem_univ,ite_true,Function.comp_apply,map_sum,map_smul]

def expect (x : E) : Op E →ₗ[ℂ] ℂ where
  toFun X := ⟪x,X x⟫_ℂ
  map_add' X Y := by rw [add_apply,inner_add_right]
  map_smul' c X := by rw [smul_apply,inner_smul_right]; rfl

lemma restricted_mean {L : ℝ} (hg : Grid d L) (hq : IsSelfAdjoint Q)
    (hh : ∀ i, star (h i) = h i) (hc : ∀ i, Commute Q (h i))
    (B : ι → G → Op E) (hb : ∀ a i, Commute Q (B a i)) (J : ℝ)
    (ρ : ι → Plane) (R r : ℝ) (v : Plane) (x : sector Q N) :
    kubo d (slice (sector Q N) ∘ h)
      (fun i => (slice_herm _ (show IsSelfAdjoint _ from hh i)).star_eq)
      (fun a => slice (sector Q N) ∘ B a) Finset.univ J ρ (fun A => ⟪x,A x⟫_ℂ) R r v =
    (∑ j, (⟪(x:E),anchored d h hh (polarization d B Finset.univ J ρ v) R r j x⟫_ℂ).re) / vol G := by
  refine (kubo_mean hg (slice (sector Q N) ∘ h) _ _ _ J ρ (expect x) R r v).trans ?_
  apply congrArg (· / vol G)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← slice_inner, slice_anchor hq hh hc (polar_neutral B hb J ρ v),slice_polar]
  rfl

end Spin

end Holsm
