module

public import Holsm.Push
public import Holsm.Momentum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H A Y : Op E} {x : E} {e f a b M R rate err t : ℝ}
  {I J : Set ℝ}

open Classical in
def proj (h : IsSelfAdjoint H) (I : Set ℝ) := diag h (fun z => if z ∈ I then 1 else 0)

lemma proj_norm (h : IsSelfAdjoint H) (I : Set ℝ) : ‖proj h I‖ ≤ 1 := by
  apply diag_bound h zero_le_one
  intro i
  split <;> simp

lemma proj_star (h : IsSelfAdjoint H) (I : Set ℝ) : star (proj h I) = proj h I := by
  classical
  rw [proj,diag_star]
  simp

lemma proj_mem (h : IsSelfAdjoint H) (I : Set ℝ) (x : E) : proj h I x ∈ levels H I :=
  diag_map h _ (fun _ hi => ite_eq_right hi) x

lemma proj_compat (h : IsSelfAdjoint H) (I : Set ℝ) (hx : x ∈ levels H J) :
    proj h I x ∈ levels H J :=
  levels_of_orth h fun i hi => by
    rw [proj,diag_inner,levels_orth h hx (apply_basis h i) hi,mul_zero]

lemma proj_split (h : IsSelfAdjoint H) (I : Set ℝ) (x : E) :
    proj h I x + proj h Iᶜ x = x := by
  classical
  apply basis_ext h
  intro i
  by_cases hi : ev h i ∈ I <;> simp [proj,diag_inner,hi]

lemma proj_remainder (h : IsSelfAdjoint H) (hx : x ∈ levels H J)
    (hi : ∀ u ∈ J, u ∉ I → u ∈ Set.Ioo e f) :
    proj h Iᶜ x ∈ levels H (Ioo e f) := by
  classical
  apply levels_of_orth h
  intro i hn
  by_cases hz : ev h i ∈ J
  · have ht : ev h i ∈ I := Classical.byContradiction fun hh => hn (hi _ hz hh)
    simp [proj,diag_inner,ht]
  rw [proj,diag_inner,levels_orth h hx (apply_basis h i) hz,mul_zero]

lemma proj_tail (h : PositiveH H) (x : E) :
    e * ‖proj h.1 (Iic e)ᶜ x‖^2 ≤ energy H x := by
  classical
  rw [proj,diag_norm,← spect_mul,h_energy h.1]
  apply spect_le h
  intro t ht
  by_cases hu : t ≤ e
  · simpa [not_lt.mpr hu] using ht
  simpa [lt_of_not_ge hu] using (le_of_not_ge hu)

lemma levels_empty (h : IsSelfAdjoint H) (hx : x ∈ levels H (Ici e))
    (hy : x ∈ levels H (Iic f)) (he : f < e) : x = 0 := by
  apply basis_ext h
  intro i
  rw [inner_zero_right]
  rcases lt_or_ge (ev h i) e with ht|ht
  · exact levels_orth h hx (apply_basis h i) (not_le.mpr ht)
  exact levels_orth h hy (apply_basis h i) (not_le.mpr (he.trans_le ht))

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {T : G → Op E} {k p : AddChar G ℂ}

omit [Fintype G] [FiniteDimensional ℂ E] in
lemma mom_iff : x ∈ momentum T k ↔ ∀ z, T z x = k z • x :=
  ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

omit [Fintype G] in
lemma proj_momentum (h : IsSelfAdjoint H) (ht : ∀ z, Commute (T z) H)
    (I : Set ℝ) (hx : x ∈ momentum T k) : proj h I x ∈ momentum T k := by
  rw [mom_iff]
  intro z
  rw [← eval_mul,proj,(diag_commute h (ht z) _).eq,eval_mul,mom_iff.mp hx z,map_smul]

omit [Fintype G] [FiniteDimensional ℂ E] in
lemma shift_momentum (h : ∀ z, T z * A = p z • (A * T z))
    (hx : x ∈ momentum T k) : A x ∈ momentum T (k+p) := by
  rw [mom_iff]
  intro z
  rw [← eval_mul,h,smul_apply,eval_mul,mom_iff.mp hx z,map_smul,AddChar.add_apply,mul_smul,
    smul_comm]

end Holsm
