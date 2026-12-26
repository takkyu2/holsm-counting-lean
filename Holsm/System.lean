module

public import Holsm.Geometry
public import Holsm.Momentum

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Finite translation-invariant local terms and on-site integer charges,
restricted to the sector with total charge N. The neighbor set covers
both term-term and term-charge commutators. -/
structure LocalTerms (τ h n : G → Op E) (N : ℤ) (nb : G → Finset G) (J : ℝ) : Prop where
  reps : Translations τ
  covH : ∀ z i, τ z * h i = h (z+i) * τ z
  covQ : ∀ z i, τ z * n i = n (z+i) * τ z
  pos : 0 < J
  herm : ∀ i, star (h i) = h i
  hermQ : ∀ i, star (n i) = n i
  bound : ∀ i, ‖h i‖ ≤ J
  boundQ : ∀ i, ‖n i‖ ≤ J
  commuteQ : ∀ i j, Commute (n i) (n j)
  integer : ∀ i, rot (n i) (2*Real.pi) = 1
  total : ∑ i, n i = (N:ℝ) • 1
  degree : ∀ i, ((nb i).card : ℝ) ≤ J
  localH : ∀ i j, j ∉ nb i → Commute (h i) (h j)
  localQ : ∀ i j, j ∉ nb i → Commute (h i) (n j)

/-- Lift of one primitive reciprocal vector, in length units.
The word bound can use the entire volume. -/
structure Winding (nb : G → Finset G) (L J : ℝ) (p : AddChar G ℂ)
    (s : G → ℝ) : Prop where
  box : ∀ i, s i ∈ Ico 0 L
  phase : ∀ i, p i = Complex.exp ((2*Real.pi*(s i/L):ℝ) * Complex.I)
  wrap : ∀ z i, s (z+i) = s i+s z ∨ s (z+i) = s i+s z-L
  range : ∀ i j, j ∈ nb i → Near L J (s i) (s j)
  words : ∀ i, ∃ w : List G, w.sum = i ∧ w.length ≤ Fintype.card G ∧
    ∀ z ∈ w, s z ≤ L/32

open Classical in
def onSet (X : G → Op E) (A : G → Prop) := ∑ i, if A i then X i else 0

def ramp (n : G → Op E) (L : ℝ) (s : G → ℝ) := ∑ i, (s i / L) • n i

variable {τ h n : G → Op E} {J L : ℝ} {N : ℤ} {nb : G → Finset G}
  {p : AddChar G ℂ} {s : G → ℝ} {z : G}
variable {X Y : G → Op E} {A B : G → Prop} {U : Op E}

omit [AddCommGroup G] in
lemma onSet_star (h : ∀ i, star (X i) = X i) (A : G → Prop) :
    star (onSet X A) = onSet X A := by
  classical
  simp [onSet,star_sum,apply_ite star,h]

omit [FiniteDimensional ℂ E] [AddCommGroup G] in
lemma onSet_comm (h : ∀ i, A i → Commute U (X i)) : Commute U (onSet X A) := by
  classical
  apply Commute.sum_right
  intro i _
  split_ifs with hi
  · exact h i hi
  · exact Commute.zero_right _

omit [FiniteDimensional ℂ E] [AddCommGroup G] in
lemma onSet_pair (h : ∀ i j, A i → B j → Commute (X i) (Y j)) :
    Commute (onSet X A) (onSet Y B) :=
  (onSet_comm fun i hi => (onSet_comm fun j hj => h i j hi hj).symm).symm

omit [FiniteDimensional ℂ E] [AddCommGroup G] in
lemma onSet_norm (h : ∀ i, ‖X i‖ ≤ J) (A : G → Prop) :
    ‖onSet X A‖ ≤ (Fintype.card G : ℝ)*J := by
  classical
  unfold onSet
  refine (norm_sum_le ..).trans ?_
  have he (i : G) : ‖if A i then X i else 0‖ ≤ J := by
    split_ifs
    · exact h _
    · rw [norm_zero]; exact (norm_nonneg _).trans (h i)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)

omit [FiniteDimensional ℂ E] in
lemma onSet_cov (z : G) (h : ∀ i, U * X i = X (z+i) * U)
    (ha : ∀ i, B (z+i) ↔ A i) : U * onSet X A = onSet X B * U := by
  classical
  rw [onSet,onSet,Finset.mul_sum,Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.addLeft z)
  intro i
  simp only [Equiv.coe_addLeft,ha]
  split_ifs
  · exact h i
  · rw [mul_zero,zero_mul]

omit [FiniteDimensional ℂ E] [AddCommGroup G] in
lemma onSet_union (h : ∀ i, A i → ¬B i) (X : G → Op E) :
    onSet X (fun i => A i ∨ B i) = onSet X A + onSet X B := by
  classical
  unfold onSet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : A i
  · simp [ha,h i ha]
  · simp [ha]

omit [FiniteDimensional ℂ E] [AddCommGroup G] in
lemma onSet_restrict (h : Commute U (∑ i, X i)) (A : G → Prop) (i : G)
    (ha : ∀ j, ¬Commute U (X j) → (A j ↔ A i)) : Commute U (onSet X A) := by
  classical
  by_cases hi : A i
  · have hs : ∑ i, X i = onSet X A + onSet X (fun j => ¬ A j) := by
      rw [← onSet_union (by exact fun _ hh hh' => hh' hh)]
      simp [onSet,Classical.em]
    have hc : Commute U (onSet X (fun j => ¬A j)) := by
      apply onSet_comm
      intro j hj
      by_contra ht
      exact hj ((ha j ht).mpr hi)
    have hu := h.sub_right hc
    rwa [hs,add_sub_cancel_right] at hu
  · apply onSet_comm
    intro j hj
    by_contra ht
    exact hi ((ha j ht).mp hj)

namespace LocalTerms

lemma transH (a : LocalTerms τ h n N nb J) (z : G) :
    Commute (τ z) (∑ i, h i) := by
  change _ * _ = _ * _
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.addLeft z) _ _ (a.covH z)

lemma hnorm (a : LocalTerms τ h n N nb J) :
    ‖∑ i, h i‖ ≤ (Fintype.card G : ℝ)*J :=
  (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a.bound i))

lemma q_total (a : LocalTerms τ h n N nb J) (X : Op E) : Commute X (∑ i, n i) := by
  rw [a.total]
  exact (Commute.one_right X).smul_right _

lemma q_pair (a : LocalTerms τ h n N nb J) (A B : G → Prop) :
    Commute (onSet n A) (onSet n B) :=
  onSet_pair fun i j _ _ => a.commuteQ i j

lemma q_integer (a : LocalTerms τ h n N nb J) (A : G → Prop) :
    rot (onSet n A) (2*Real.pi) = 1 := by
  classical
  let Y (i : G) := if A i then n i else 0
  have hc (i j) : Commute (Y i) (Y j) := by
    unfold Y
    split_ifs
    · exact a.commuteQ _ _
    all_goals simp
  have hh (i) : rot (Y i) (2*Real.pi) = 1 := by
    unfold Y
    split_ifs
    · exact a.integer i
    · simp [rot]
  suffices ∀ M : Finset G, rot (∑ i ∈ M, Y i) (2*Real.pi) = 1 from this _
  intro M
  induction M using Finset.induction_on with
  | empty => simp [rot]
  | @insert i M hi ih =>
    rw [Finset.sum_insert hi,rot_add (Commute.sum_right _ _ _ (fun j _ => hc i j)),hh,ih,one_mul]

lemma ramp_star (a : LocalTerms τ h n N nb J) (L : ℝ) (s : G → ℝ) :
    star (ramp n L s) = ramp n L s := by
  simp only [ramp,star_sum,star_smul,star_trivial,a.hermQ]

lemma ramp_comm (a : LocalTerms τ h n N nb J) (L : ℝ) (s : G → ℝ) (A : G → Prop) :
    Commute (ramp n L s) (onSet n A) := by
  apply Commute.sum_left
  intro i _
  exact (onSet_comm (fun j _ => a.commuteQ i j)).smul_left _

end LocalTerms

end Holsm
