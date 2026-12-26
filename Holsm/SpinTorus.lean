module

public import Holsm.SpinBox

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical
open Module

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}

namespace Torus

variable (X : Torus A)

lemma terms (a : Room A X.p J) : X.interaction = a.term := rfl

variable [Nonempty σ]

lemma bottom (a : Room A X.p J) : X.E₀ = a.bottom := by
  change sInf (Set.range (ev a.self)) = _
  apply IsLeast.csInf_eq
  exact ⟨⟨a.index.choose,rfl⟩,by rintro _ ⟨i,rfl⟩;exact a.index.choose_spec i⟩

lemma K_eq (a : Room A X.p J) : X.K = a.box.H := by
  rw [K,X.bottom a,a.H]
  rfl

lemma count_eq (a : Room A X.p J) (n : ℤ) (e f : ℝ) :
    X.count n e f = a.box.sectorCount n e f := by
  rw [count,Box.sectorCount,X.K_eq a,a.Q]
  rfl

end Torus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma spectral_sum {H K : Op E} (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (d : ℝ) (he : H + (d:ℂ) • 1 = K) (f : ℝ → ℝ) :
    (∑ i, f (ev h i + d)) = ∑ j, f (ev k j) := by
  have ht (i : Idx E) : K (basisH h i) = ((ev h i + d:ℝ):ℂ) • basisH h i := by
    rw [← he,add_apply,smul_apply,one_apply_eq_self,apply_basis h,Complex.ofReal_add,add_smul]
  let w i j := ‖⟪basisH h i,basisH k j⟫_ℂ‖^2
  have hs (i j) : f (ev h i + d) * w i j = f (ev k j) * w i j := by
    by_cases hh : ev h i + d = ev k j
    · rw [hh]
    simp [w,level_orth k (ht i) (apply_basis k j) hh]
  have hr (i) : ∑ j, w i j = 1 := by
    unfold w
    simp_rw [← inner_conj_symm (basisH h i),Complex.norm_conj]
    rw [OrthonormalBasis.sum_sq_norm_inner_right,(basisH h).orthonormal.norm_eq_one,one_pow]
  have hc (j) : ∑ i, w i j = 1 := by
    unfold w
    rw [OrthonormalBasis.sum_sq_norm_inner_right,(basisH k).orthonormal.norm_eq_one,one_pow]
  calc
    _ = ∑ i, ∑ j, f (ev h i+d) * w i j := by simp only [← Finset.mul_sum,hr,mul_one]
    _ = ∑ j, f (ev k j) := by rw [Finset.sum_comm]; simp only [hs,← Finset.mul_sum,hc,mul_one]

variable [Nonempty σ]

lemma Torus.pressure_eq (X : Torus A) {a : Room A X.p J} (b : a.box.Physical M)
    {T : ℝ} (ht : 0 < T) : X.pressure T = pressureAt b a.bottom T := by
  have he := spectral_sum b.pos.1 X.herm a.bottom a.raw (fun y => Real.exp (-y/T))
  rw [Torus.pressure,ite_eq_right ht.ne',pressureAt,thermal,he]

end Spin

end Holsm
