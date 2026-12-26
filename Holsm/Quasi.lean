module

public import Holsm.Observation
public import Holsm.Shell

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma low_norm {H : Op E} (h : IsSelfAdjoint H) {ε : ℝ} {x : E} (hx : ‖x‖ = 1)
    (he : x ∈ levels H (Icc 0 ε)) : ‖H x‖ ≤ |ε| := by
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  have hm (i) : ‖(ev h i:ℂ)‖^2*‖⟪basisH h i,x⟫_ℂ‖^2 ≤
      ε^2*‖⟪basisH h i,x⟫_ℂ‖^2 := by
    by_cases ht : ev h i ∈ Icc (0:ℝ) ε
    · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (sq_nonneg _)
    rw [levels_orth h he (apply_basis h i) ht,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
  rw [← diag_self h,diag_norm,spect,sq_abs]
  refine (Finset.sum_le_sum (fun i _ => hm i)).trans_eq ?_
  rw [← Finset.mul_sum,OrthonormalBasis.sum_sq_norm_inner_right,hx,one_pow,mul_one]

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J : ℝ}
variable {s : Source} {z : κ → s.G} {B : ι → s.G → Op s.E}

structure Canonical (s : Source) (B : ι → s.G → Op s.E) (J : ℝ)
    (T : s.G → Op s.E) (k : AddChar s.G ℂ) : Prop where
  atoms : Orbitals s.d s.h B J
  full : s.inside = Finset.univ
  pos : PositiveH s.K
  unit : ‖s.Ω‖ = 1
  rep : Translations T
  ham : ∃ c : ℝ, s.K = bulk s.h + (c:ℂ) • 1
  fixed : ∃ n : ℤ, ∑ a, totalQ (B a) = (n:ℂ) • 1
  trans : ∀ z i, T z * s.h i = s.h (z+i) * T z
  cov : ∀ a z i, T z * B a i = B a (z+i) * T z
  ref : s.Ω ∈ momentum T k

variable {T : s.G → Op s.E} {k : AddChar s.G ℂ}

lemma Canonical.obs (h : Canonical s B J T k) : Observation s B J := by
  obtain ⟨c,hc⟩ := h.ham
  refine ⟨h.atoms,h.pos,h.unit,0,(c:ℂ) • 1,by rw [hc,add_zero],by simp,
    fun i => ⟨(Commute.one_left _).smul_left _,fun a => (Commute.one_left _).smul_left _⟩,?_,
    fun i _ j _ => ⟨Commute.zero_left _,fun a => Commute.zero_left _⟩⟩
  rw [norm_zero]
  exact mul_nonneg h.atoms.grid.jpos.le (side_pos _).le

lemma Canonical.sector (h : Canonical s B J T k) (a : Stencil s.d ρ z w J) :
    Sector (relabeled s z w B) T k := by
  refine ⟨h.full,h.rep,h.ham,?_,?_,weave_cov _ _ h.cov,h.ref⟩
  · obtain ⟨n,hn⟩ := h.fixed
    exact ⟨n,(a.total B).trans hn⟩
  · intro y
    obtain ⟨c,hc⟩ := h.ham
    change Commute _ s.K
    rw [hc]
    refine Commute.add_right ?_ ((Commute.one_right _).smul_right _)
    change _ * _ = _ * _
    rw [bulk,Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ (h.trans y)

lemma full_mask {S : ℕ → Source} (h : ∀ i, (S i).inside = Finset.univ) : regularMask S := by
  classical
  have hh (i : ℕ) (R : ℝ) : (S i).edge R = ∅ := by
    ext x
    simp [Source.edge,Source.core,h]
  intro R _
  simp only [hh,Finset.card_empty,Nat.cast_zero,zero_div]
  exact tendsto_const_nhds

end Holsm
