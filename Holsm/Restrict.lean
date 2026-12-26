module

public import Holsm.System

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

lemma restrict_dyn {A : Type*} [CStarAlgebra A] {F G X : A} {t C : ℝ}
    (hf : star F = -F) (ht : 0 ≤ t)
    (h : ∀ u ∈ Icc 0 t, ‖bracket (G-F) (evolve G X u)‖ ≤ C) :
    ‖evolve G X t - evolve F X t‖ ≤ C*t := by
  let d := fun s => evolve (-F) (bracket (G-F) (evolve G X s)) s
  have hi (s) : HasDerivAt (fun u => evolve (-F) (evolve G X u) u) (d s) s := by
    apply moving_frame
    rw [show bracket F (evolve G X s) + bracket (G-F) (evolve G X s) =
      bracket G (evolve G X s) by unfold bracket; noncomm_ring]
    exact evolve_ode ..
  have hd : Continuous d := by
    let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have he := evo_cont G X
    unfold d bracket
    unfold evolve at *
    fun_prop
  have hh : star (-F) = -(-F) := by rw [star_neg,hf]
  have hs := step_bound (C:=C) hi hd ht (fun u hu => by
    rw [show d u = _ from rfl,evolve_isometry hh]
    exact h u hu)
  have he (B D : A) : evolve (-F) (B-D) t = evolve (-F) B t - evolve (-F) D t := by
    simp only [evolve,mul_sub,sub_mul]
  rw [← evolve_isometry hh (_-_ ) t,he,evo_cancel]
  simpa only [evolve_zero] using hs

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {τ h n : G → Op E} {J L : ℝ} {N : ℤ} {nb : G → Finset G}
  {p : AddChar G ℂ} {s : G → ℝ} {z : G}
variable {u T t : ℝ} {k : ℕ}

def SCharge (n : G → Op E) (L : ℝ) (s : G → ℝ) (u : ℝ) :=
  onSet n (fun i => strip L u (s i))
def keep (L u : ℝ) (s : G → ℝ) (i : G) := front L u (s i) ∨ back L (s i)

def tailBound (J V L t : ℝ) :=
  V * (V * (2*J^2 * Real.exp (speed J J J * t - L/32))) * t

namespace LocalTerms

lemma short (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s)
    (hl : 64*J ≤ L) (hu : u ∈ Icc 0 (L/32)) :
    ShortRange (fun i => Complex.I • h i)
      ((Fintype.card G : ℝ)⁻¹ • SCharge n L s u) Finset.univ nb
      (fun i => margin L (s i)) J J J := by
  have hL : 0 < L := by linarith [a.pos]
  constructor
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    exact onSet_norm a.boundQ _
  intro i
  refine ⟨iskew (a.herm i),by simpa [norm_smul] using a.bound i,?_,
    Finset.subset_univ _,a.degree i,?_,?_⟩
  · intro hm
    have he : Commute (h i) (SCharge n L s u) := by
      apply onSet_restrict (a.q_total _) _ i
      intro j hj
      exact near_inside hl (w.box i) (w.box j) hu hm
        (w.range i j (by_contradiction (fun ht => hj (a.localQ i j ht))))
    exact ((he.smul_left _).smul_right _).eq
  · exact fun j _ hj => (((a.localH i j hj).smul_left _).smul_right _).eq
  · exact fun j hj => margin_le hL (w.box i) (w.box j) (w.range i j hj)

lemma far_comm (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s)
    (hl : 64*J ≤ L) (hu : u ∈ Icc 0 (L/32)) (ht : 0 ≤ t) {i : G} (hi : ¬keep L u s i) :
    ‖bracket (Complex.I • h i) (evolve (Complex.I • (∑ i, h i)) (SCharge n L s u) t)‖ ≤
      (Fintype.card G : ℝ) * (2*J^2 * Real.exp (speed J J J*t - L/32)) := by
  classical
  have hL : 0 < L := by linarith [a.pos]
  obtain ⟨hf,hb⟩ := not_or.mp hi
  have hm := outside hL (w.box i) hu hf hb
  have hh := (a.short w hl hu).cone a.pos a.pos ht i
  have eq (r : ℝ) (B X D : Op E) : bracket D (evolve B (r • X) t) =
      r • bracket D (evolve B X t) := by
    simp only [bracket,evolve,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [← Finset.smul_sum,eq,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)] at hh
  exact hh.trans (by
    gcongr
    exact (min_le_right ..).trans (Real.exp_le_exp.mpr (by linarith)))

lemma omitted_comm (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s)
    (hl : 64*J ≤ L) (hu : u ∈ Icc 0 (L/32)) {v : ℝ} (hv : v ∈ Icc 0 t) :
    ‖bracket (Complex.I • (∑ i, h i) - Complex.I • onSet h (keep L u s))
      (evolve (Complex.I • (∑ i, h i)) (SCharge n L s u) v)‖ ≤
      (Fintype.card G : ℝ) * ((Fintype.card G : ℝ)* (2*J^2*Real.exp (speed J J J*t-L/32))) := by
  classical
  have he : ∑ i, h i = onSet h (keep L u s) + onSet h (fun i => ¬keep L u s i) := by
    rw [← onSet_union (by exact fun _ hh hh' => hh' hh)]
    simp [onSet,Classical.em]
  let X := evolve (Complex.I • (∑ i, h i)) (SCharge n L s u) v
  have hf : Complex.I • (∑ i, h i) - Complex.I • onSet h (keep L u s) =
      ∑ i, if ¬keep L u s i then Complex.I • h i else 0 := by
    rw [he,smul_add,add_sub_cancel_left,onSet,Finset.smul_sum]
    simp [smul_ite]
  rw [hf,bracket_sum]
  refine (norm_sum_le ..).trans ?_
  have hv' : speed J J J * v ≤ speed J J J * t :=
    mul_le_mul_of_nonneg_left hv.2 (by have := a.pos; unfold speed; positivity)
  have hb (i : G) :
      ‖bracket (if ¬keep L u s i then Complex.I • h i else 0) X‖ ≤
        (Fintype.card G : ℝ)* (2*J^2*Real.exp (speed J J J*t-L/32)) := by
    by_cases hi : keep L u s i
    · rw [ite_eq_right (not_not.mpr hi)]
      simp only [bracket,zero_mul,mul_zero,sub_self,norm_zero]
      positivity
    · rw [ite_eq_left hi]
      exact (a.far_comm w hl hu hv.1 hi).trans (by gcongr)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb i

theorem restrict_average (a : LocalTerms τ h n N nb J) (w : Winding nb L J p s)
    (hl : 64*J ≤ L) (hu : u ∈ Icc 0 (L/32)) (hT : 0 < T) (k : ℕ) :
    ‖smear T (Complex.I • (∑ i, h i)) (SCharge n L s u) k -
      smear T (Complex.I • onSet h (keep L u s)) (SCharge n L s u) k‖ ≤
      tailBound J (Fintype.card G) L (k*T) := by
  apply smear_diff hT
  intro t ht
  refine (restrict_dyn (iskew (onSet_star a.herm _)) ht.1
    (fun _ hv => a.omitted_comm w hl hu ⟨hv.1,hv.2.trans ht.2⟩)).trans ?_
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

end LocalTerms

end Holsm
