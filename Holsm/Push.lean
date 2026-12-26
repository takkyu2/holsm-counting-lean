module

public import Holsm.Through

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

/-- A lower bound for the next step with a prescribed error in the
squared norm. -/
def Boost {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Y A : Op E) (rate err : ℝ) : Prop :=
  ∀ v : E, rate * ‖Y v‖^2 ≤ ‖Y (A v)‖^2 + err*‖v‖^2

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

variable {ε d : ℝ} {w : Band ε} {u t : N.Modes} {z : Plane} {i : ℕ}

lemma cost_positive (N : BulkNet) (hr : 0 < r) (w : Band ε) : 0 < N.screenMax r w :=
  mul_pos (local_cost_pos N.jpos w.fast.1 hr) (mul_pos (by norm_num) N.jpos)

namespace Screen

variable (s : Screen N r w d)

def speed (s : Screen N r w d) := s.L * triple (localCost N.J w.C r) N.J
def flipCost (s : Screen N r w d) := s.L * (s.L * quad (localCost N.J w.C r) N.J)

lemma commute_mode (p : N.Modes) (i : ℕ) (k : AddChar (N.src i).G ℂ) :
    ‖bracket (s.keep p i) (lineMode (N.valid i) r w.g k)‖ ≤ s.speed / side (N.src i).G := by
  refine (s.lf.comm (N.monitor_herm r w p i) _).trans ?_
  rw [monitor,watch,spatial_forward (N.valid i),speed,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (spatial_mode (N.valid i) s.hr w.fast w.fast w.fast _ _) s.lf.1.le

lemma commute_keep (p q : N.Modes) (i : ℕ) :
    ‖bracket (s.keep p i) (s.keep q i)‖ ≤ s.flipCost / side (N.src i).G := by
  refine (s.lf.comm (N.monitor_herm r w p i) _).trans ?_
  rw [bracket_sym,flipCost,mul_div_assoc,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((s.lf.comm (N.monitor_herm r w q i) _).trans ?_) s.lf.1.le
  rw [monitor,monitor,watch,watch,spatial_forward (N.valid i),spatial_forward (N.valid i)]
  exact mul_le_mul_of_nonneg_left (spatial_pair (N.valid i) s.hr w.fast w.fast w.fast w.fast _ _)
    s.lf.1.le

lemma joint_bound (p q u : N.Modes) (i : ℕ) : ‖s.joint p q u i‖ ≤ 1 :=
  contract_product (s.contract u i).1
    (contract_product (s.contract q i).1 (s.contract p i).1)

lemma joint_comm (p q u : N.Modes) (i : ℕ) (k : AddChar (N.src i).G ℂ) :
    ‖bracket (s.joint p q u i) (lineMode (N.valid i) r w.g k)‖ ≤
      3*(s.speed / side (N.src i).G) := by
  refine (contract_bracket (s.contract u i).1
    (contract_product (s.contract q i).1 (s.contract p i).1)
    (s.commute_mode u i k)
    (contract_bracket (s.contract q i).1 (s.contract p i).1
      (s.commute_mode q i k) (s.commute_mode p i k))).trans_eq ?_
  ring

lemma adjust (p q u t : N.Modes) (ht : t = p ∨ t = q ∨ t = u) (i : ℕ) :
    ∃ X : Op (N.src i).E, ‖X‖ ≤ 1 ∧
      ‖s.joint p q u i - s.keep t i * X‖ ≤ 2*(s.flipCost / side (N.src i).G) := by
  rcases ht with rfl|rfl|rfl
  · exact ⟨_,contract_product (s.contract u i).1 (s.contract q i).1,
      move_first (s.contract u i).1 (s.contract q i).1 (s.commute_keep u t i)
        (s.commute_keep q t i)⟩
  · exact ⟨_,contract_product (s.contract u i).1 (s.contract p i).1,
      move_middle (s.contract p i).1 (s.commute_keep u t i)⟩
  · refine ⟨_,contract_product (s.contract q i).1 (s.contract p i).1,?_⟩
    rw [joint,sub_self,norm_zero]
    exact mul_nonneg zero_le_two ((norm_nonneg _).trans (s.commute_keep t t i))

def tol (_s : Screen N r w d) := d/(8 * N.screenMax r w)

lemma tol_pos : 0 < s.tol := by
  have := s.hd
  have := cost_positive N s.hr.1 w
  unfold tol
  positivity

lemma nearby_mode (t : N.Modes) (i : ℕ) (k : AddChar (N.src i).G ℂ)
    (ht : t i ∈ mesh (N.src i).d x s.tol) (hk : k ∈ mesh (N.src i).d x s.tol)
    (v : (N.src i).E) :
    energy (N.monitor r w t i) v ≤ ‖lineMode (N.valid i) r w.g k v‖^2 + d/2*‖v‖^2 := by
  obtain ⟨a,ha,ha'⟩ := mesh_iff.mp ht
  obtain ⟨b,hb,hb'⟩ := mesh_iff.mp hk
  have hh : ‖a-b‖ ≤ 2*s.tol := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub a x b).trans
      (add_le_add ha' ((norm_sub_rev x b).le.trans hb'))
  let D := watch (N.valid i) r w.g k
  have he : ‖N.monitor r w t i - D‖ ≤ d/2 := by
    have hv := cost_positive N s.hr.1 w
    unfold D
    rw [monitor,watch,watch,spatial_forward (N.valid i),spatial_forward (N.valid i)]
    refine (spatial_lip (N.valid i) s.hr w.fast w.fast ha hb).trans ?_
    rw [mul_assoc (2:ℝ) (localCost ..),← screenMax]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
    unfold tol
    field_simp
    ring
  have hf : energy D v ≤ ‖lineMode (N.valid i) r w.g k v‖^2 := by
    rw [lineMode_eq]; exact forward_le ..
  have hg := (le_abs_self _).trans ((energy_norm (N.monitor r w t i - D) v).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
  rw [show energy (N.monitor r w t i - D) v = energy (N.monitor r w t i) v - energy D v by
    simp [energy]] at hg
  linarith only [hg,hf]

def margin (s : Screen N r w d) (i : ℕ) :=
  (N.screenMax r w+d)*(2*(s.flipCost/side (N.src i).G)) +
    (3*(s.speed/side (N.src i).G))^2

lemma margin_zero : Tendsto s.margin atTop (𝓝 0) := by
  have hh (a : ℝ) : Tendsto (fun i => a/side (N.src i).G) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop N.large
  unfold margin
  simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add] using (((hh s.flipCost).const_mul 2).const_mul (N.screenMax r w+d)).add
    (((hh s.speed).const_mul 3).pow 2)

lemma boost (p q u t : N.Modes) (ht : t = p ∨ t = q ∨ t = u)
    (i : ℕ) (k : AddChar (N.src i).G ℂ)
    (ht' : t i ∈ mesh (N.src i).d x s.tol) (hk : k ∈ mesh (N.src i).d x s.tol) :
    Boost (s.joint p q u i) (lineMode (N.valid i) r w.g k) (d/4) (s.margin i) := by
  obtain ⟨X,hX,he⟩ := s.adjust p q u t ht i
  exact through (s.joint_bound p q u i) (contract_product (s.contract t i).1 hX)
    (monitor_norm s.hr w t i) s.hd he (fun v => s.low t i (X v))
    (s.nearby_mode t i k ht' hk) (s.joint_comm p q u i k)

end Screen
end BulkNet

end Holsm
