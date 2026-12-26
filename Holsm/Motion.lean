module

public import Holsm.Split

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {P U V W X Y K S Z A B : Op E} {t ε : ℝ} {c : ℂ}

lemma moved_mul (U V P : Op E) : moved (U*V) P = moved U (moved V P) := by
  simp only [moved,star_mul,mul_assoc]

lemma moved_eq (h : U ∈ unitary (Op E)) :
    ‖moved U P - P‖ = ‖bracket P U‖ := by
  rw [← uright h (_-_),sub_mul,moved,mul_assoc _ (star U) U,
    Unitary.star_mul_self_of_mem h,mul_one,bracket,norm_sub_rev]

lemma motion (h : U ∈ unitary (Op E)) (X Y : Op E) :
    ‖moved U X - moved U Y‖ = ‖X-Y‖ := by
  rw [moved,moved,← sub_mul,← mul_sub,uright (Unitary.star_mem h),uleft h]

lemma motion_left (h : U ∈ unitary (Op E)) (V W P : Op E) :
    ‖moved (U*V) P - moved (U*W) P‖ = ‖moved V P - moved W P‖ := by
  rw [moved_mul,moved_mul,motion h]

lemma moved_phase (hc : ‖c‖ = 1) (U P : Op E) :
    moved (c • U) P = moved U P := by
  have he : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    norm_num
  rw [moved,star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← mul_smul,he,one_smul]
  rfl

lemma moved_translate (h : U ∈ unitary (Op E)) (hp : Commute U P)
    (hc : ‖c‖ = 1) (he : U * V = c • (W * U)) :
    ‖bracket (moved V P) U‖ = ‖moved W P - moved V P‖ := by
  have hi : moved U P = P := (ucomm_iff h).mpr hp.eq
  rw [← moved_eq h,← moved_mul,he,moved_phase hc,moved_mul,hi]

lemma delta_comm (hp : IsStarProjection P) (X Y : Op E) :
    ‖bracket P X‖ ≤ ‖bracket P Y‖ + 2*‖Y-X‖ := by
  rw [show bracket P X = bracket P Y - (P*(Y-X) - (Y-X)*P) by
    unfold bracket; noncomm_ring]
  exact (norm_sub_le ..).trans (add_le_add le_rfl
    ((norm_sub_le ..).trans (by rw [two_mul]; exact add_le_add (pcontract hp _) (pcontract' hp _))))

lemma moved_bound (hp : IsStarProjection P)
    (hk : star K = K) (hx : star X = X) {T : ℝ} {k : ℕ} (ht : 0 ≤ t)
    (hy : ‖bracket P Y‖ + 2*‖Y - smear T (Complex.I • K) X k‖ ≤ ε) :
    ‖moved (rotated T k K X t) P - moved (rot X t) P‖ ≤ ε*t := by
  let D := smear T (Complex.I • K) X k
  have hd : star (-D) = -D := by rw [star_neg,smear_star (iskew hk) hx]
  have hs : ‖bracket P (-D)‖ ≤ ε := by
    rw [show bracket P (-D) = -bracket P D by unfold bracket; noncomm_ring,norm_neg]
    exact (delta_comm hp D Y).trans hy
  rw [rotated,moved_mul,motion (rot_mem hx _),← rot_neg,moved_eq (rot_mem hd _)]
  exact (rot_intertwine hd hd P ht).trans (mul_le_mul_of_nonneg_right hs ht)

lemma two_ends (hz : Z ∈ unitary (Op E)) (he : X ∈ unitary (Op E))
    (h₀ : Commute U Z) (h₁ : Commute V Z) (hx : Commute X Z) (hy : X * Y = W)
    (hv : ‖moved (V * Z) P - moved Y P‖ ≤ ε)
    (hu : ‖moved (U * Z) P - moved W P‖ ≤ ε) :
    ‖moved (X * V) P - moved U P‖ ≤ 2*ε := by
  rw [← motion_left hz,← mul_assoc,← hx.eq,mul_assoc,← h₁.eq,← h₀.eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (moved W P) _).trans ?_
  rw [← hy,motion_left he,norm_sub_rev (moved (X*Y) P),hy,two_mul]
  exact add_le_add hv hu

lemma bracket_product (hu : U ∈ unitary (Op E)) (hv : V ∈ unitary (Op E)) (P : Op E) :
    ‖bracket P (U*V)‖ ≤ ‖bracket P U‖ + ‖bracket P V‖ := by
  rw [show bracket P (U*V) = bracket P U * V + U * bracket P V by
    unfold bracket;noncomm_ring]
  exact (norm_add_le ..).trans_eq (by rw [uright hv,uleft hu])

end Holsm
