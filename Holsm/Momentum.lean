module

public import Holsm.Path

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Module

namespace Holsm

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def multiplicity (T : G → Op E) (P : Op E) (k : AddChar G ℂ) := finrank ℂ (fiber T P k)

def fourierP (T : G → Op E) (k : AddChar G ℂ) : Op E :=
  (Fintype.card G : ℝ)⁻¹ • ∑ z, k (-z) • T z

variable {T : G → Op E} {P F R H : Op E} {k a : AddChar G ℂ} {x : E} {c s b g t : ℝ}

omit [FiniteDimensional ℂ E] in
lemma fourier_fix (hx : ∀ z, T z x = k z • x) : fourierP T k x = x := by
  have he (z : G) : (k (-z) • T z) x = x := by
    rw [smul_apply,hx,← mul_smul,← k.map_add_eq_mul,
      neg_add_cancel,k.map_zero_eq_one,one_smul]
  rw [fourierP,smul_apply,sum_apply]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)]

lemma fourier_eigen (h : Translations T) (k : AddChar G ℂ) (w : G) :
    T w * fourierP T k = k w • fourierP T k := by
  rw [fourierP,mul_smul_comm,smul_comm (k w),Finset.mul_sum]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft w)
  intro z
  simp only [Equiv.coe_addLeft,mul_smul_comm,← h.add,← mul_smul,← k.map_add_eq_mul]
  rw [show w + -(w+z) = -z by abel]

lemma fourier_range (h : Translations T) (hx : fourierP T k x = x) (w : G) :
    T w x = k w • x := by
  calc
    _ = (T w * fourierP T k) x := by rw [eval_mul,hx]
    _ = _ := by rw [fourier_eigen h,smul_apply,hx]

lemma fourier_idem (h : Translations T) (k : AddChar G ℂ) :
    fourierP T k * fourierP T k = fourierP T k := by
  apply ContinuousLinearMap.ext
  intro y
  change fourierP T k (fourierP T k y) = fourierP T k y
  apply fourier_fix
  intro z
  rw [← eval_mul,fourier_eigen h,smul_apply]

omit [FiniteDimensional ℂ E] in
lemma avg_norm (X : G → Op E) (k : AddChar G ℂ) (h : ∀ z, ‖X z‖ ≤ c) :
    ‖(Fintype.card G : ℝ)⁻¹ • ∑ z, k (-z) • X z‖ ≤ c := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine (norm_sum_le ..).trans ?_
  have hh : ∀ z, ‖k (-z) • X z‖ ≤ c := by
    intro z; rw [norm_smul,k.norm_apply,one_mul]; exact h z
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

lemma fourier_contract [Nontrivial E] (h : Translations T) (k : AddChar G ℂ) :
    ‖fourierP T k‖ ≤ 1 :=
  avg_norm T k fun z => (CStarRing.norm_of_mem_unitary (h.unit z)).le

lemma fourier_approx (h : ∀ z, ‖bracket P (T z)‖ ≤ c) (k : AddChar G ℂ) :
    ‖bracket P (fourierP T k)‖ ≤ c := by
  unfold bracket fourierP
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp only [mul_smul_comm,smul_mul_assoc,← smul_sub]
  exact avg_norm (fun z => bracket P (T z)) k h

lemma shifted_sector (h : Cut H P b g) (ht : Translations T)
    (hs : ∀ z, Commute (T z) H)
    (hr : ∀ z, T z * R = a z • (R * T z))
    (hx : fourierP T k x = x) : P (R x) ∈ fiber T P (k+a) := by
  refine ⟨pfix h.proj _,fun z => ?_⟩
  rw [← eval_mul,(h.preserves (ht.unit z) (hs z)).eq,eval_mul,← eval_mul (T z) R,
    hr,smul_apply,eval_mul,fourier_range ht hx,map_smul,map_smul,
    map_smul,AddChar.add_apply,mul_smul,smul_comm]

omit [FiniteDimensional ℂ E] in
lemma close_cycle (a : AddChar G ℂ) (m : AddChar G ℂ → ℕ)
    (h : ∀ k, m k ≤ m (k+a)) (k : AddChar G ℂ) : m k = m (k+a) := by
  have aux (n : ℕ) : m (k+a) ≤ m (k + (n+1) • a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,← add_assoc]
      exact ih.trans (h _)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α:=AddChar G ℂ))
  have hx : (n+1) • a = 0 := by rw [← Nat.succ_eq_add_one,← hn]; exact card_nsmul_eq_zero
  exact le_antisymm (h k) (by simpa only [hx,add_zero] using aux n)

/-- Continuous transport with small commutators. Uses an injection at each
step and the torsion of the character group. -/
theorem transport [Nontrivial E] (h : Cut H P b g) (ht : Translations T)
    (hsym : ∀ z, Commute (T z) H) {L : ℝ → Op E}
    (hpos : 0 ≤ t) (hl : Continuous L) (h0 : L 0 = 1)
    (hu : ∀ u ∈ Icc 0 t, L u ∈ unitary (Op E))
    (hr : R ∈ unitary (Op E)) (hend : ∀ z, T z * R = a z • (R * T z))
    (hs : 0 < s) (hs' : s ≤ 1/4)
    (hc : ∀ u ∈ Icc 0 t, ∀ z, ‖bracket (moved (L u) P) (T z)‖ ≤ s/2)
    (hn : ∀ y, ‖y‖ = 1 → P y = y → 2*s < ‖P ((R*L t) y)‖)
    (k : AddChar G ℂ) : multiplicity T P k = multiplicity T P (k+a) := by
  refine close_cycle a (multiplicity T P) (fun j => ?_) k
  have hstart : Feasible (moved (L 0) P) (fourierP T j) s (multiplicity T P j) := by
    refine ⟨fiber T P j,le_rfl,fun x hx => ⟨fourier_fix hx.2,?_⟩⟩
    rw [moved,h0,star_one,one_mul,mul_one]
    change ‖x - P x‖ ≤ _
    rw [hx.1,sub_self,norm_zero]
    positivity
  have ha := across (L:=fun u => moved (L u) P) (by unfold moved; fun_prop) hpos
    (fun u hu' => moved_proj (hu u hu') h.proj) (fourier_idem ht j) (fourier_contract ht j)
    (fun u hu' => fourier_approx (hc u hu') j) hs.le hs' hstart
  exact path_end h.proj (hu t (right_mem_Icc.mpr hpos)) hr rfl hs hs' hn
    (fun _ hx => shifted_sector h ht hsym hend hx) ha

end Holsm
