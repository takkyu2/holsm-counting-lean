module

public import Holsm.Pair

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {V : Type*} [CStarAlgebra V] {X Y U : V} {D a b c : ℝ}

lemma Jacobi_le (X Y U : V) :
    ‖bracket (bracket X Y) U‖ ≤ 2*‖X‖*‖bracket Y U‖ + 2*‖Y‖*‖bracket X U‖ := by
  have he : bracket (bracket X Y) U = bracket X (bracket Y U) - bracket Y (bracket X U) := by
    unfold bracket; noncomm_ring
  rw [he]
  exact (norm_sub_le ..).trans (add_le_add (bracket_norm ..) (bracket_norm ..))

lemma double_le (hx : ‖X‖ ≤ D) (hy : ‖Y‖ ≤ D) (hu : ‖U‖ ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hxy : ‖bracket X Y‖ ≤ D*a^2) (hxu : ‖bracket X U‖ ≤ D*b^2)
    (hyu : ‖bracket Y U‖ ≤ D*c^2) :
    ‖bracket (bracket X Y) U‖ ≤ 2*D^2*(a*b+a*c) := by
  have hd := (norm_nonneg _).trans hx
  have h1 : ‖bracket (bracket X Y) U‖ ≤ 2*D^2*a^2 := by
    refine (bracket_norm ..).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hxy (by norm_num)) hu
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : ‖bracket (bracket X Y) U‖ ≤ 2*D^2*(b+c)^2 := by
    refine (Jacobi_le ..).trans ?_
    calc
      _ ≤ 2*D*(D*c^2) + 2*D*(D*b^2) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ D^2*b*c from by positivity]
  rw [← mul_add,← mul_assoc]
  rcases le_total a (b+c) with hh|hh
  · rw [sq a,← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  · rw [sq (b+c),← mul_assoc] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
      (by positivity))

lemma double_sub (hx : ‖X‖ ≤ D) (hy : ‖Y‖ ≤ D) (hu : ‖U‖ ≤ a)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hxy : ‖bracket X Y‖ ≤ D*c^2)
    (hxu : ‖bracket X U‖ ≤ a*b^2) (hyu : ‖bracket Y U‖ ≤ a*b^2) :
    ‖bracket (bracket X Y) U‖ ≤ 4*D*a*b*c := by
  have hd := (norm_nonneg _).trans hx
  have ha := (norm_nonneg _).trans hu
  rcases le_total c b with hh|hh
  · refine (bracket_norm ..).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hxy (by norm_num)) hu
      (norm_nonneg _) (by positivity)).trans (by
        linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ D*a*c by positivity),
          show 0 ≤ D*a*b*c by positivity])
  · refine (Jacobi_le ..).trans ?_
    calc
      _ ≤ 2*D*(a*b^2) + 2*D*(a*b^2) := by gcongr
      _ = 4*D*a*b*b := by ring
      _ ≤ _ := by gcongr

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def meanBracket (p : AddChar G ℂ) (X Y : G → Op E) :=
  bracket (star (four p X)) (four p Y)

variable {d : G → Plane} {J : ℝ}

omit [FiniteDimensional ℂ E] in
lemma cost_matrix {A : G → G → Op E} {B : ℝ}
    (ha : ∀ i, ∑ j, ‖A i j‖ ≤ B) :
    ‖(vol G:ℂ)⁻¹ • ∑ i, ∑ j, A i j‖ ≤ B := by
  have hv := vol_pos G
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hv.le,inv_mul_le_iff₀ hv]
  refine (norm_sum_le ..).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,vol] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (norm_sum_le ..).trans (ha i))

lemma average_norm (grid : Grid d J) (p : AddChar G ℂ) {A B : G → Op E} (hc : 0 ≤ D)
    (hab : ∀ i j, ‖bracket (star (A i)) (B j)‖ ≤ D*tail 1 (sep d i j)) :
    ‖meanBracket p A B‖ ≤ D*(98*J) := by
  rw [meanBracket,four_bracket]
  apply cost_matrix
  intro i
  simp only [norm_smul,AddChar.norm_apply,one_mul]
  refine (Finset.sum_le_sum fun j _ => hab i j).trans ?_
  rw [← Finset.mul_sum]
  simpa using mul_le_mul_of_nonneg_left (sum_tail grid i zero_lt_one le_rfl) hc

lemma average_ad (p : AddChar G ℂ) (A B : G → Op E) (Z : Op E) :
    bracket (meanBracket p A B) Z = (vol G : ℂ)⁻¹ • ∑ i, ∑ j,
      p (i-j) • bracket (bracket (star (A i)) (B j)) Z := by
  change commL Z (meanBracket p A B) = _
  simp only [meanBracket,four_bracket,map_smul,map_sum]
  rfl

def triple (D J : ℝ) := 4*D^2*(98*J)^2
def quad (D J : ℝ) := 4*D*(D*(98*J) + triple D J)*(98*J)

lemma average_local (grid : Grid d J) (p : AddChar G ℂ) {A B : G → Op E} {Z : Op E}
    (k : G) (_hc : 0 ≤ D) (ha : ∀ i, ‖A i‖ ≤ D) (hb : ∀ i, ‖B i‖ ≤ D) (hz : ‖Z‖ ≤ D)
    (hab : ∀ i j, ‖bracket (star (A i)) (B j)‖ ≤ D*tail 1 (sep d i j)^2)
    (haz : ∀ i, ‖bracket (star (A i)) Z‖ ≤ D*tail 1 (sep d i k)^2)
    (hbz : ∀ i, ‖bracket (B i) Z‖ ≤ D*tail 1 (sep d i k)^2) :
    ‖bracket (meanBracket p A B) Z‖ ≤ triple D J / vol G := by
  have hv := vol_pos G
  have hj := grid.jpos
  rw [average_ad,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hv.le,
    ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ hv.le
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun _ _ => norm_sum_le ..).trans ?_)
  simp only [norm_smul,AddChar.norm_apply,one_mul]
  let t := fun i j => tail 1 (sep d i j)
  have ht (i j : G) : 0 ≤ t i j := (tail_pos zero_lt_one (sep_nn ..)).le
  have hs (i : G) : ∑ j, t i j ≤ 98*J := by
    simpa [t] using sum_tail grid i zero_lt_one le_rfl
  have hs' (i : G) : ∑ j, t j i ≤ 98*J := by
    simpa only [t,grid.sep_symm _ i] using hs i
  have he (i j : G) : ‖bracket (bracket (star (A i)) (B j)) Z‖ ≤
      2*D^2*(t i j*t i k + t i j*t j k) :=
    double_le ((norm_star _).le.trans (ha i)) (hb j) hz (ht _ _) (ht _ _) (ht _ _)
      (hab _ _) (haz _) (hbz _)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  have h₁ : ∑ i, ∑ j, t i j*t i k ≤ (98*J)^2 := by
    simp only [← Finset.sum_mul]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (ht i k)).trans ?_
    rw [← Finset.mul_sum,sq]
    exact mul_le_mul_of_nonneg_left (hs' _) (by positivity)
  have h₂ : ∑ i, ∑ j, t i j*t j k ≤ (98*J)^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs' i) (ht i k)).trans ?_
    rw [← Finset.mul_sum,sq]
    exact mul_le_mul_of_nonneg_left (hs' _) (by positivity)
  unfold triple
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2*D^2)).trans_eq (by ring)

lemma average_mode (p : AddChar G ℂ) {A : G → Op E} {Z : Op E}
    (h : ∀ i, ‖bracket Z (A i)‖ ≤ D/vol G) :
    ‖bracket Z (four p A)‖ ≤ D/side G := by
  have hu := four_bound p (fun i => bracket Z (A i)) h
  have he : bracket Z (four p A) = four p (fun i => bracket Z (A i)) := by
    simp only [four,bracket,mul_smul_comm,smul_mul_assoc,smul_sub,Finset.mul_sum,
      Finset.sum_mul,Finset.sum_sub_distrib]
  rw [he]
  have hl := side_pos G
  exact hu.trans_eq (by rw [← side_sq]; field_simp)

lemma average_double (grid : Grid d J) (p : AddChar G ℂ) {A B : G → Op E} {Z : Op E}
    (hc : 0 ≤ D) (ha : ∀ i, ‖A i‖ ≤ D) (hb : ∀ i, ‖B i‖ ≤ D) (hz : ‖Z‖ ≤ D*(98*J))
    (hab : ∀ i j, ‖bracket (star (A i)) (B j)‖ ≤ D*tail 1 (sep d i j)^2)
    (haz : ∀ i, ‖bracket Z (star (A i))‖ ≤ triple D J/vol G)
    (hbz : ∀ i, ‖bracket Z (B i)‖ ≤ triple D J/vol G) :
    ‖bracket (meanBracket p A B) Z‖ ≤ quad D J / side G := by
  have hl := side_pos G
  have hj := grid.jpos
  let L := D*(98*J) + triple D J
  have hu : ‖Z‖ ≤ L := hz.trans (le_add_of_nonneg_right (by unfold triple; positivity))
  have he : triple D J / vol G ≤ L*(1/side G)^2 := by
    rw [div_pow,one_pow,side_sq,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (vol_pos G).le
  rw [average_ad]
  apply cost_matrix
  intro i
  simp only [norm_smul,AddChar.norm_apply,one_mul]
  have ht (j) := double_sub ((norm_star _).le.trans (ha i)) (hb j) hu
    (tail_pos zero_lt_one (sep_nn ..)).le (by positivity : 0 ≤ 1/side G) (hab _ _)
    ((bracket_flip ..).le.trans ((haz _).trans he)) ((bracket_flip ..).le.trans ((hbz _).trans he))
  refine (Finset.sum_le_sum fun j _ => ht j).trans ?_
  rw [← Finset.mul_sum]
  have hi : ∑ j, tail 1 (sep d i j) ≤ 98*J := by simpa using sum_tail grid i zero_lt_one le_rfl
  have hp := (norm_nonneg _).trans hu
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by unfold L quad; ring)

end Holsm
