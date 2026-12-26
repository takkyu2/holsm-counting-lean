module

public import Holsm.SpectralCut
public import Holsm.Primitive

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace LatticeOrbit

def cost (J : ℝ) := 6*J^3 + 2*J + J*(1+J)^2

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {d : G → Plane} {h n : G → Op E} {J r : ℝ} {Q : Op E} {x y : G}
variable {τ : G → Op E} {N : ℤ}

def shifted (h : G → Op E) (J : ℝ) (i : G) := h i + (J:ℂ) • 1

omit [AddCommGroup G] [FiniteDimensional ℂ E] in
lemma shifted_sum (h : G → Op E) (J : ℝ) :
    ∑ i, shifted h J i = bulk h + ((vol G*J:ℝ):ℂ) • 1 := by
  simp only [shifted,bulk,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    vol,Complex.ofReal_mul,Complex.ofReal_natCast,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]

lemma bulk_bound (a : Micro d h n J) : ‖bulk h‖ ≤ vol G*J :=
  (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a.bound i).trans_eq
    (by rw [nsmul_eq_mul]; rfl))

lemma local_shift (a : Micro d h n J) (t : Translations τ)
    (hh : ∀ z i, τ z * h i = h (z+i) * τ z) (hn : ∀ z i, τ z * n i = n (z+i) * τ z)
    (hz : ∀ i, rot (n i) (2*Real.pi) = 1) (hq : totalQ n = (N:ℝ) • 1) :
    LocalTerms τ (shifted h J) n N (neighborhood d J) (cost J) := by
  have hj := a.grid.jpos
  have h₀ : 2*J ≤ cost J := by
    unfold cost
    linarith [show 0 ≤ J*(1+J)^2 by positivity,show 0 ≤ J^3 by positivity]
  have h₁ : J ≤ cost J := by linarith
  refine ⟨t,?_,hn,hj.trans_le h₁,?_,a.charge,?_,fun i => (a.amount i).trans h₁,
    a.abelian,hz,hq,?_,?_,?_⟩
  · intro z i
    simp only [shifted,mul_add,add_mul,hh,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  · intro i
    simp [shifted,a.herm]
  · intro i
    have hs : ‖(J:ℂ) • (1:Op E)‖ ≤ J := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hj.le]
      apply mul_le_of_le_one_right hj.le
      exact (1:Op E).opNorm_le_bound zero_le_one fun v => by simp
    exact (norm_add_le ..).trans ((add_le_add (a.bound i) hs).trans (by linarith))
  · intro i
    refine (a.grid.upper i J hj.le).trans ?_
    unfold cost; linarith [show 0 ≤ J^3 by positivity]
  · intro i j hne
    have he := a.disjoint i j (lt_of_not_ge fun hi => hne (patch_iff.mpr hi))
    exact (he.add_left ((Commute.one_left _).smul_left _)).add_right
      ((Commute.one_right _).smul_right _)
  · intro i j hne
    have he := a.off i j (lt_of_not_ge fun hi => hne (patch_iff.mpr hi))
    exact he.add_left ((Commute.one_left _).smul_left _)

end LatticeOrbit

open LatticeOrbit

/-- Spectral version of the multiplicity theorem. Neither the winding
witnesses nor the projector nor an energy-origin convention are inputs. -/
theorem lattice_orbit (J : ℝ) (hJ : 0 < J) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧
    ∀ {G E : Type} [AddCommGroup G] [Fintype G] [NormedAddCommGroup E]
      [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
      {d : G → Plane} {τ h n : G → Op E} {N : ℤ} {b g : ℝ},
      Micro d h n J → side G/J ≤ breadth d → L₀ ≤ side G →
      Translations τ → (∀ z i, τ z * h i = h (z+i) * τ z) →
      (∀ z i, τ z * n i = n (z+i) * τ z) →
      (∀ i, rot (n i) (2*Real.pi) = 1) → totalQ n = (N:ℝ) • 1 →
      vacant (bulk h) b g → C * Real.log (side G)/side G ≤ g →
      ∀ k p : AddChar G ℂ,
        countAt (bulk h) τ k (Iic b) = countAt (bulk h) τ (k + N • p) (Iic b) := by
  have hk : 6*J^3 ≤ LatticeOrbit.cost J := by
    unfold LatticeOrbit.cost
    linarith [show 0 ≤ J*(1+J)^2 by positivity]
  obtain ⟨C,L,hC,hl,hm⟩ := orbit_count _ (lt_of_lt_of_le (by positivity) hk)
  refine ⟨C,max (max L 2) (96*J^2),hC,by positivity,?_⟩
  intro G E _ _ _ _ _ _ d τ h n N b g a hs hL t hh hn hz hq hv hg k p
  obtain ⟨hl',hd⟩ := max_le_iff.mp hL
  have hp : 1 < side G := lt_of_lt_of_le (by norm_num) ((le_max_right ..).trans hl')
  have hg' : 0 < g := lt_of_lt_of_le
    (div_pos (mul_pos hC (Real.log_pos hp)) (side_pos _)) hg
  have he : IsSelfAdjoint (bulk h) := a.bulk_star
  rcases lt_or_ge b (-(vol G*J)) with hb|hb
  · rw [empty_below he (bulk_bound a) hb,empty_below he (bulk_bound a) hb]
  have hc := spectral_cut he (bulk_bound a) hb hg' hv
  rw [← shifted_sum] at hc
  rw [← proj_count he,← proj_count he]
  exact hm (local_shift a t hh hn hz hq) (a.grid.regular hs hd hk)
    ((le_max_left ..).trans hl') hc hg k p

end Holsm
