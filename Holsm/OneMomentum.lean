module

public import Holsm.Thermodynamics
public import Holsm.Trace

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : Op E} {T : G → Op E} {k : AddChar G ℂ} {W : Submodule ℂ E}
variable {a b : ℝ}

lemma one_momentum_exp (t : Translations T) (hw : ∀ z, ∀ x ∈ W, T z x ∈ W)
    {B : ℝ} (h : Real.exp B ≤ finrank ℂ W) :
    ∃ k : AddChar G ℂ, Real.exp (B - Real.log (vol G)) ≤ (finrank ℂ ↥(W ⊓ momentum T k)) := by
  let R (k : AddChar G ℂ) : ℝ := finrank ℂ ↥(W ⊓ momentum T k)
  have he : (∑ _k : AddChar G ℂ, Real.exp (B-Real.log (vol G))) ≤ ∑ k, R k := by
    have hv := vol_pos G
    unfold R
    rw [Finset.sum_const,Finset.card_univ,AddChar.card_eq,nsmul_eq_mul,Real.exp_sub,
      Real.exp_log hv,← Nat.cast_sum,sector_resolution t hw]
    exact (le_of_eq (mul_div_cancel₀ _ hv.ne')).trans h
  obtain ⟨k,_,hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  exact ⟨k,hk⟩

lemma one_momentum (t : Translations T) (hw : ∀ z, ∀ x ∈ W, T z x ∈ W)
    {B : ℝ} (h : Real.exp B ≤ finrank ℂ W) :
    ∃ k : AddChar G ℂ, B - Real.log (vol G) ≤ Real.log (finrank ℂ ↥(W ⊓ momentum T k)) := by
  obtain ⟨k,hk⟩ := one_momentum_exp t hw h
  exact ⟨k,(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hk)).mpr hk⟩

theorem sector_momentum_count (N : BulkNet) (hb : N.Bottom) (hi : N.Interior)
    {J : ℝ} (hj : 0 < J) :
    ∃ a c B u₀ : ℝ, a ∈ Ioo (0:ℝ) 1 ∧ 0 < c ∧ 0 < B ∧ 0 < u₀ ∧
    ∀ (b : Box), b.Physical J → b.Fits N J → ∀ T : b.G → Op b.E,
    Translations T → (∀ z, Commute (T z) b.H) → (∀ z, Commute (T z) b.Q) →
    ∀ u ∈ Ioc (0:ℝ) u₀, B ≤ side b.G*u →
      ∃ (q : ℤ) (k : AddChar b.G ℂ), c*vol b.G*u^((3:ℝ)/4)-Real.log (vol b.G) ≤
        Real.log (finrank ℂ ↥(inWindow b.H T k (Icc (a*u*vol b.G) (u*vol b.G)) ⊓ sector b.Q q)) := by
  obtain ⟨_,_,_,_,_,h⟩ := extensive_count N hb hi hj
  obtain ⟨ha,hc,hB,hu,hx⟩ := h.density
  refine ⟨_,_,_,_,ha,hc,hB,hu,?_⟩
  intro b p g T hT ht hq u hu' hL
  obtain ⟨q,hh⟩ := hx b p g u hu' hL
  suffices ∀ l v : ℝ, ∀ M, Real.exp M ≤ b.sectorCount q l v →
      ∃ k, M-Real.log (vol b.G) ≤
        Real.log (finrank ℂ ↥(inWindow b.H T k (Icc l v) ⊓ sector b.Q q)) by
    obtain ⟨k,hk⟩ := this _ _ _ hh
    exact ⟨q,k,hk⟩
  intro l v M hh'
  have hm (z) (x) (hy : x ∈ band b.H (sector b.Q q) l v) :
      T z x ∈ band b.H (sector b.Q q) l v := by
    refine ⟨?_,sector_map (hq z).symm hy.2⟩
    have hc' : Commute (T z) (proj p.pos.1 (Icc l v)) := diag_commute _ (ht z) _
    change T z x ∈ levels b.H (Icc l v)
    rw [← proj_fixed p.pos.1,← eval_mul,← hc'.eq,eval_mul,(proj_fixed p.pos.1).mpr hy.1]
  obtain ⟨k,hk⟩ := one_momentum hT hm hh'
  refine ⟨k,?_⟩
  rwa [inWindow,inf_right_comm]

end Holsm
